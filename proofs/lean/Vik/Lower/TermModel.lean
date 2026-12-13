import Vik.Lower.Unsat

/-!
# A term model of the surface laws

Every script that passes the checks has a model of its laws
(`SProblem.Laws`), over the rationals: so `Trace.unsat` does not hold
vacuously. The model's objects are codes (`Code`): the element of an
uninterpreted sort, a datatype term, an array (finite updates of a default
array), a function symbol. The datatypes are the ground constructor terms,
as SMT-LIB defines them.
-/

set_option linter.unusedSectionVars false

namespace Vik.Lower

open Lean.Grind Vik.Real Vik.Low Vik.Surf

/-- The objects of the term model. -/
inductive Code where
  /-- The element of uninterpreted sort `s`. -/
  | atom (s : Nat)
  /-- Constructor `C` applied to `args`. -/
  | ctor (C : Nat) (args : List (Val Rat Code))
  /-- An array of sort `s`: the default of its element sort, but at the indices
      of `entries`. -/
  | arr (s : Nat) (entries : List (Val Rat Code × Val Rat Code))
  /-- The function of symbol `k`. -/
  | fn (k : Nat)

namespace TermModel

/-- The values of the term model. -/
abbrev V := Val Rat Code

variable (SP : SProblem)

/-! ## Defaults -/

/-- A value of sort `s` after `k` rounds, as `SProblem.inhabitedStep` finds
    the sort inhabited: a datatype's from its first constructor whose fields
    have values. -/
def dfltR : Nat → Nat → Option V
  | 0, _ => none
  | k + 1, s =>
    match SP.datatypes.lookup s with
    | some cs =>
      (cs.find? fun c => (SP.fnArgs c.1).all fun a => (dfltR k a).isSome).map fun c =>
        .obj (.ctor c.1 ((SP.fnArgs c.1).map fun a => (dfltR k a).getD (.bool false)))
    | none =>
      match SP.sig.sorts[s]? with
      | some (.fn _ r) => if (dfltR k r).isSome then some (.bool false) else none
      | some (.array _ e) => if (dfltR k e).isSome then some (.obj (.arr s [])) else none
      | some .bool => some (.bool false)
      | some .user => some (.obj (.atom s))
      | some _ => some (.num 0)
      | none => none

/-- The default of sort `s`. -/
def dflt (s : Nat) : V := (dfltR SP SP.sig.sorts.length s).getD (.bool false)

theorem find?_isSome_eq_any {α : Type} (p : α → Bool) : ∀ l : List α, (l.find? p).isSome = l.any p
  | [] => rfl
  | a :: l => by
    simp only [List.find?_cons, List.any_cons]
    cases p a <;> simp [find?_isSome_eq_any p l]

/-- `inhabitedStep` rounds are those of `dfltR`. -/
theorem inhabited_rounds (hfa : ∀ C, ∀ a ∈ SP.fnArgs C, a < SP.sig.sorts.length)
    (hfn : ∀ (s : Nat) (as : List Nat) (r : Nat), SP.sig.sorts[s]? = some (SSort.fn as r) → r < SP.sig.sorts.length)
    (har : ∀ (s i e : Nat), SP.sig.sorts[s]? = some (SSort.array i e) → e < SP.sig.sorts.length) :
    ∀ k s, s < SP.sig.sorts.length →
      (Nat.repeat SP.inhabitedStep k (List.replicate SP.sig.sorts.length false)).getD s false =
        (dfltR SP k s).isSome := by
  intro k
  induction k with
  | zero => intro s hs; simp [Nat.repeat, dfltR, hs]
  | succ k ih =>
    intro s hs
    simp only [Nat.repeat, SProblem.inhabitedStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hs]
    simp only [Option.map_some, Option.getD_some, dfltR]
    cases hl : SP.datatypes.lookup s with
    | some cs =>
      simp only [Option.isSome_map, find?_isSome_eq_any]
      apply List.any_congr rfl
      intro c
      exact all_congr' (fun a ha => ih a (hfa _ a ha))
    | none =>
      simp only
      cases hs' : SP.sig.sorts[s]? with
      | none => rfl
      | some so =>
        cases so with
        | fn as r => simp only; rw [ih r (hfn _ _ _ hs')]; split <;> simp_all
        | array i e => simp only; rw [ih e (har _ _ _ hs')]; split <;> simp_all
        | _ => rfl

/-! ## Arrays

An array is a finite map from indices to elements, the other indices taking
the default element. Two lists of entries may make the same map, so the
domain keeps one list per map (`rep`), which makes arrays extensional. -/

open Classical in
/-- The element at `x` among `entries`, the first entry with index `x`. -/
noncomputable def look : List (V × V) → V → Option V
  | [], _ => none
  | (y, v) :: l, x => if y = x then some v else look l x

open Classical in
/-- The list of entries chosen for the map `f`, when a list makes it. -/
noncomputable def rep (f : V → Option V) : List (V × V) :=
  Classical.epsilon fun l => look l = f

theorem look_rep {l : List (V × V)} : look (rep (look l)) = look l :=
  Classical.epsilon_spec (p := fun l' => look l' = look l) ⟨l, rfl⟩

theorem rep_nil : rep (fun _ => none) = [] := by
  have h : look (rep (fun _ => none)) = fun _ => none := look_rep (l := [])
  generalize rep (fun _ => none) = l at h
  cases l with
  | nil => rfl
  | cons p l =>
    have := congrFun h p.1
    simp [look] at this

/-! ## Domains

The domain of each sort but the function sorts: the values the laws fix, the
element of an uninterpreted sort, the ground constructor terms, and the
arrays in their chosen form whose entries are in the domains, none at the
default element. -/

/-- The value of sort `s` in the term model, for the sorts that are not
    functions. -/
inductive InDom : Nat → V → Prop where
  | bool {s : Nat} (b : Bool) : SP.sig.sorts[s]? = some .bool → InDom s (.bool b)
  | int {s : Nat} (k : Int) : SP.sig.sorts[s]? = some .int → InDom s (.num (k : Rat))
  | real {s : Nat} (r : Rat) : SP.sig.sorts[s]? = some .real → InDom s (.num r)
  | bv {s w : Nat} (k : Int) : SP.sig.sorts[s]? = some (.bv w) → 0 ≤ k → k < 2 ^ w →
      InDom s (.num (k : Rat))
  | atom {s : Nat} : SP.sig.sorts[s]? = some .user → SP.datatypes.lookup s = none →
      InDom s (.obj (.atom s))
  | ctor {s : Nat} {cs : List (Nat × Nat × List Nat)} {C T : Nat} {Ss : List Nat} (xs : List V) :
      SP.datatypes.lookup s = some cs → (C, T, Ss) ∈ cs → xs.length = (SP.fnArgs C).length →
      (∀ (i a : Nat) (x : V), (SP.fnArgs C)[i]? = some a → xs[i]? = some x → InDom a x) →
      InDom s (.obj (.ctor C xs))
  | arr {s i e : Nat} (l : List (V × V)) : SP.sig.sorts[s]? = some (.array i e) → rep (look l) = l →
      (∀ x v, look l x = some v → InDom i x) → (∀ x v, look l x = some v → InDom e v) →
      (∀ x v, look l x = some v → v ≠ dflt SP e) →
      InDom s (.obj (.arr s l))

/-- Whether sort `s` is a function sort. -/
def IsFn (s : Nat) : Prop := ∃ as r, SP.sig.sorts[s]? = some (SSort.fn as r)

/-- A default found after `k` rounds is in the domain, for a sort that is not
    a function's whose datatype fields and array elements are not either. -/
theorem dfltR_dom (hcf : ∀ C, ∀ a ∈ SP.fnArgs C, ¬ IsFn SP a) :
    ∀ k s v, ¬ IsFn SP s → dfltR SP k s = some v → InDom SP s v := by
  intro k
  induction k with
  | zero => intro s v _ h; simp [dfltR] at h
  | succ k ih =>
    intro s v hs h
    simp only [dfltR] at h
    cases hl : SP.datatypes.lookup s with
    | some cs =>
      rw [hl] at h
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      have hm := List.mem_of_find?_eq_some hc
      have hp := List.find?_some hc
      simp only [List.all_eq_true] at hp
      refine InDom.ctor (C := c.1) (T := c.2.1) (Ss := c.2.2) _ hl hm (by simp) ?_
      intro i a x ha hx
      rw [List.getElem?_map, ha] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      have hsome := hp a (List.mem_of_getElem? ha)
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      rw [hy] at hx; simp only [Option.getD_some] at hx; subst hx
      exact ih a y (hcf _ a (List.mem_of_getElem? ha)) hy
    | none =>
      rw [hl] at h
      simp only at h
      cases hs' : SP.sig.sorts[s]? with
      | none => rw [hs'] at h; cases h
      | some so =>
        rw [hs'] at h
        cases so with
        | fn as r => exact absurd ⟨as, r, hs'⟩ hs
        | array i e =>
          simp only at h
          split at h
          · simp only [Option.some.injEq] at h; subst h
            refine InDom.arr [] hs' ?_ (by simp [look]) (by simp [look]) (by simp [look])
            have : look [] = fun _ => none := by funext x; rfl
            rw [this]; exact rep_nil
          · cases h
        | bool => simp only [Option.some.injEq] at h; subst h; exact InDom.bool _ hs'
        | user => simp only [Option.some.injEq] at h; subst h; exact InDom.atom hs' hl
        | int => simp only [Option.some.injEq] at h; subst h; exact_mod_cast InDom.int 0 hs'
        | real => simp only [Option.some.injEq] at h; subst h; exact InDom.real 0 hs'
        | bv w => simp only [Option.some.injEq] at h; subst h; exact_mod_cast InDom.bv (w := w) 0 hs' (by omega) (Int.pow_pos (by omega))

/-! ## Symbols -/

/-- The sort of symbol `k`. -/
def declSort (k : Nat) : Nat := SP.sig.decls.getD k 0

/-- The result sort of symbol `k`: its sort's result for a function, its sort
    otherwise. -/
def resSort (k : Nat) : Nat :=
  match SP.sig.sorts[declSort SP k]? with
  | some (.fn _ r) => r
  | _ => declSort SP k

/-- The element sort of array sort `s`. -/
def elemSort (s : Nat) : Nat :=
  match SP.sig.sorts[s]? with
  | some (.array _ e) => e
  | _ => 0

/-- `k` is a constructor. -/
def IsCtor (k : Nat) : Prop := ∃ d cs T Ss, (d, cs) ∈ SP.datatypes ∧ (k, T, Ss) ∈ cs

/-- `k` is the tester of constructor `C`. -/
def TesterOf (k C : Nat) : Prop := ∃ d cs Ss, (d, cs) ∈ SP.datatypes ∧ (C, k, Ss) ∈ cs

/-- `k` is the `i`-th selector of constructor `C`. -/
def SelOf (k C i : Nat) : Prop :=
  ∃ d cs T Ss, (d, cs) ∈ SP.datatypes ∧ (C, T, Ss) ∈ cs ∧ Ss[i]? = some k

open Classical in
/-- What the symbols that are not definitions do: a constructor builds its
    term, a tester and a selector read the root, any other symbol takes the
    default of its result sort. -/
noncomputable def baseApp (k : Nat) (xs : List V) : V :=
  if IsCtor SP k then .obj (.ctor k xs)
  else if h : ∃ C, TesterOf SP k C then
    match xs with
    | [.obj (.ctor C' _)] => .bool (decide (C' = h.choose))
    | _ => .bool false
  else if h : ∃ C i, SelOf SP k C i then
    match xs with
    | [.obj (.ctor C' ys)] =>
      if C' = h.choose then (ys[h.choose_spec.choose]?).getD (dflt SP (resSort SP k))
      else dflt SP (resSort SP k)
    | _ => dflt SP (resSort SP k)
  else dflt SP (resSort SP k)

/-- The definition of symbol `k`, by its place among the definitions. -/
def defIdx (k : Nat) : Option Nat := SP.defs.findIdx? (·.sym == k)

/-- The depth of symbol `k`: one past its definition's place, `0` for a
    symbol without a definition. A definition uses only symbols of smaller
    depths (`SProblem.defOk`). -/
def depth (k : Nat) : Nat := ((defIdx SP k).map (· + 1)).getD 0

/-! ## Functions

The value of a symbol of a function sort is the code of one symbol among
those of its graph, the same for all of them (`canon`), which makes
functions extensional. It is one of least depth, so that a definition's body
sees the same functions at every stage. -/

/-- `k` and `j` have the same sort and the same graph `g` on the domain. -/
def Same (g : Nat → List V → V) (k j : Nat) : Prop :=
  SP.sig.decls[k]? = SP.sig.decls[j]? ∧
    ∀ xs, Forall2 (InDom SP) (SP.fnArgs k) xs → g k xs = g j xs

open Classical in
/-- The symbol whose code is the value of symbol `k`: one of least depth with
    its graph. -/
noncomputable def canon (g : Nat → List V → V) (k : Nat) : Nat :=
  Classical.epsilon fun j => Same SP g k j ∧ ∀ j', Same SP g k j' → depth SP j ≤ depth SP j'

/-- The functions of sort `s`: the codes of the symbols' values. -/
def FnDom (g : Nat → List V → V) (s : Nat) (v : V) : Prop :=
  ∃ k, SP.sig.decls[k]? = some s ∧ v = .obj (.fn (canon SP g k))

open Classical in
/-- Array `l` of sort `s` updated with element `v` at `x`. -/
noncomputable def update (s : Nat) (l : List (V × V)) (x v : V) : V → Option V :=
  fun y => if y = x then (if v = dflt SP (elemSort SP s) then none else some v) else look l y

/-- The model of graph `g`: a function symbol's value is the code of its
    canonical symbol, any other symbol's its graph on no arguments. -/
noncomputable def build (g : Nat → List V → V) : Surf.Model Rat Code where
  const k := if SP.isFn (declSort SP k) then .obj (.fn (canon SP g k)) else g k []
  app f xs :=
    match f, xs with
    | .obj (.fn k), _ => g k xs
    | .obj (.arr s l), [x] => (look l x).getD (dflt SP (elemSort SP s))
    | _, _ => .bool false
  store a x v :=
    match a with
    | .obj (.arr s l) => .obj (.arr s (rep (update SP s l x v)))
    | _ => a
  divZero _ := 0
  idivZero _ := 0
  imodZero _ := 0
  dom s v := if SP.isFn s then FnDom SP g s v else InDom SP s v

/-- The value of definition `j` on arguments `xs` in model `M`: its body's,
    the parameters bound to `xs`. -/
noncomputable def defVal (M : Surf.Model Rat Code) (j : Nat) (xs : List V) : V :=
  match SP.defs[j]? with
  | some d => Surf.val (M.toInterp.bind d.params xs) d.nodes d.root
  | none => .bool false

/-- The model at stage `n`: the definitions before the `n`-th take the values
    of their bodies, each in the model of its own stage; the others the
    default of their result sorts. -/
noncomputable def stage (n : Nat) : Surf.Model Rat Code :=
  build SP fun k xs =>
    match defIdx SP k with
    | some j => if j < n then defVal SP (stage j) j xs else dflt SP (resSort SP k)
    | none => baseApp SP k xs
termination_by n
decreasing_by assumption

/-- The graph of stage `n`. -/
noncomputable def gr (n k : Nat) (xs : List V) : V :=
  match defIdx SP k with
  | some j => if j < n then defVal SP (stage SP j) j xs else dflt SP (resSort SP k)
  | none => baseApp SP k xs

theorem stage_eq (n : Nat) : stage SP n = build SP (gr SP n) := by rw [stage]; rfl

/-- A model with parameters `ps` bound to `vs`. -/
def bindM (M : Surf.Model Rat Code) (ps : List Nat) (vs : List V) : Surf.Model Rat Code :=
  { M.toInterp.bind ps vs with dom := M.dom }

/-! ## The facts the checks give -/

/-- What the model needs of the sorts (`SProblem.sortsOk`, `inhabitedOk`,
    `fnSortsOk`). -/
structure SortFacts : Prop where
  fn : ∀ (s : Nat) (as : List Nat) (r : Nat), SP.sig.sorts[s]? = some (SSort.fn as r) →
    (∀ a ∈ as, a < SP.sig.sorts.length ∧ ¬ IsFn SP a) ∧ r < SP.sig.sorts.length ∧ ¬ IsFn SP r
  array : ∀ (s i e : Nat), SP.sig.sorts[s]? = some (SSort.array i e) →
    i < SP.sig.sorts.length ∧ ¬ IsFn SP i ∧ e < SP.sig.sorts.length ∧ ¬ IsFn SP e
  decls : ∀ (k s : Nat), SP.sig.decls[k]? = some s → s < SP.sig.sorts.length
  dt : ∀ d cs, (d, cs) ∈ SP.datatypes → SP.sig.sorts[d]? = some .user
  inh : ∀ s, s < SP.sig.sorts.length → ¬ IsFn SP s → InDom SP s (dflt SP s)

variable {SP}

theorem isFn_iff (s : Nat) : SP.isFn s = true ↔ IsFn SP s := by
  unfold SProblem.isFn IsFn
  split <;> simp_all

theorem not_isFn {s : Nat} {so : SSort} (h : SP.sig.sorts[s]? = some so) (hs : ∀ as r, so ≠ .fn as r) :
    ¬ IsFn SP s := by
  rintro ⟨as, r, e⟩; rw [h] at e; cases e; exact hs as r rfl

theorem exists_min_by (P : Nat → Prop) (f : Nat → Nat) :
    ∀ n j, f j = n → P j → ∃ j, P j ∧ ∀ j', P j' → f j ≤ f j' := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro j hj hp
    by_cases h : ∀ j', P j' → f j ≤ f j'
    · exact ⟨j, hp, h⟩
    · simp only [Classical.not_forall, Nat.not_le] at h
      obtain ⟨j', hp', hlt⟩ := h
      exact ih (f j') (hj ▸ hlt) j' rfl hp'

theorem fnArgs_same {k j : Nat} (h : SP.sig.decls[k]? = SP.sig.decls[j]?) : SP.fnArgs k = SP.fnArgs j := by
  unfold SProblem.fnArgs; rw [h]

theorem same_refl (g : Nat → List V → V) (k : Nat) : Same SP g k k := ⟨rfl, fun _ _ => rfl⟩

theorem same_symm {g : Nat → List V → V} {k j : Nat} (h : Same SP g k j) : Same SP g j k :=
  ⟨h.1.symm, fun xs hx => (h.2 xs (fnArgs_same h.1 ▸ hx)).symm⟩

theorem same_trans {g : Nat → List V → V} {k j l : Nat} (h : Same SP g k j) (h' : Same SP g j l) :
    Same SP g k l :=
  ⟨h.1.trans h'.1, fun xs hx => (h.2 xs hx).trans (h'.2 xs (fnArgs_same h.1 ▸ hx))⟩

theorem canon_spec (g : Nat → List V → V) (k : Nat) :
    Same SP g k (canon SP g k) ∧ ∀ j', Same SP g k j' → depth SP (canon SP g k) ≤ depth SP j' := by
  obtain ⟨j, hj⟩ := exists_min_by (Same SP g k) (depth SP) _ k rfl (same_refl g k)
  exact Classical.epsilon_spec (p := fun j => Same SP g k j ∧ ∀ j', Same SP g k j' → depth SP j ≤ depth SP j') ⟨j, hj⟩

theorem canon_same (g : Nat → List V → V) (k : Nat) : Same SP g k (canon SP g k) := (canon_spec g k).1

theorem canon_eq {g : Nat → List V → V} {k k' : Nat} (h : Same SP g k k') : canon SP g k = canon SP g k' := by
  unfold canon
  congr 1
  funext j
  apply propext
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨same_trans (same_symm h) h1, fun j' h' => h2 j' (same_trans h h')⟩
  · rintro ⟨h1, h2⟩
    exact ⟨same_trans h h1, fun j' h' => h2 j' (same_trans (same_symm h) h')⟩

theorem canon_depth (g : Nat → List V → V) (k : Nat) : depth SP (canon SP g k) ≤ depth SP k :=
  (canon_spec g k).2 k (same_refl g k)

/-! ## Arrays satisfy their laws -/

open Classical in
theorem look_filter (x : V) : ∀ (l : List (V × V)) (y : V),
    look (l.filter fun p => !decide (p.1 = x)) y = if y = x then none else look l y
  | [], y => by simp [look]
  | (a, b) :: l, y => by
    by_cases ha : a = x
    · subst ha
      simp only [List.filter_cons, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
      rw [look_filter a l y]
      by_cases hy : y = a
      · simp [hy]
      · simp [hy, look, Ne.symm hy]
    · simp only [List.filter_cons, ha, decide_false, Bool.not_false, ite_true, look]
      rw [look_filter x l y]
      by_cases hy : y = x
      · subst hy; simp [ha]
      · simp [hy]

theorem update_real (s : Nat) (l : List (V × V)) (x v : V) :
    ∃ l', look l' = update SP s l x v := by
  classical
  by_cases hv : v = dflt SP (elemSort SP s)
  · refine ⟨l.filter fun p => !decide (p.1 = x), ?_⟩
    funext y; rw [look_filter]; simp [update, hv]
  · refine ⟨(x, v) :: l, ?_⟩
    funext y
    by_cases hy : y = x
    · subst hy; simp [look, update, hv]
    · simp [look, update, hy, Ne.symm hy]

theorem look_rep_update (s : Nat) (l : List (V × V)) (x v : V) :
    look (rep (update SP s l x v)) = update SP s l x v := by
  obtain ⟨l', hl'⟩ := update_real (SP := SP) s l x v
  rw [← hl']; exact look_rep

theorem mem_of_lookup {β : Type} {s : Nat} {b : β} : ∀ {l : List (Nat × β)}, l.lookup s = some b → (s, b) ∈ l
  | [], h => by simp at h
  | (a, c) :: l, h => by
    simp only [List.lookup_cons] at h
    split at h
    · rename_i e; simp only [Option.some.injEq] at h; subst h
      have : s = a := by simpa using e
      subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup h)

variable (hF : SortFacts SP)
include hF

/-- A value of an array sort is an array of that sort in its chosen form. -/
theorem dom_arr {s i e : Nat} {a : V} (hs : SP.sig.sorts[s]? = some (.array i e)) (h : InDom SP s a) :
    ∃ l, a = .obj (.arr s l) ∧ rep (look l) = l ∧ (∀ x v, look l x = some v → InDom SP i x) ∧
      (∀ x v, look l x = some v → InDom SP e v) ∧ (∀ x v, look l x = some v → v ≠ dflt SP e) := by
  cases h with
  | arr l hs' hr h1 h2 h3 =>
    rw [hs] at hs'; cases hs'
    exact ⟨l, rfl, hr, h1, h2, h3⟩
  | ctor xs hl _ _ _ =>
    have := hF.dt _ _ (mem_of_lookup hl)
    rw [hs] at this; cases this
  | atom hs' _ => rw [hs] at hs'; cases hs'
  | bool _ hs' => rw [hs] at hs'; cases hs'
  | int _ hs' => rw [hs] at hs'; cases hs'
  | real _ hs' => rw [hs] at hs'; cases hs'
  | bv _ hs' _ _ => rw [hs] at hs'; cases hs'

theorem lookup_user {s : Nat} {cs : List (Nat × Nat × List Nat)} (h : SP.datatypes.lookup s = some cs) :
    SP.sig.sorts[s]? = some .user :=
  hF.dt _ _ (mem_of_lookup h)

theorem dflt_dom {s : Nat} (hs : s < SP.sig.sorts.length) (hn : ¬ IsFn SP s) : InDom SP s (dflt SP s) :=
  hF.inh s hs hn

omit hF in
theorem build_dom {g : Nat → List V → V} {s : Nat} {v : V} (hn : ¬ IsFn SP s) :
    (build SP g).dom s v ↔ InDom SP s v := by
  have : SP.isFn s = false := by
    cases h : SP.isFn s
    · rfl
    · exact absurd ((isFn_iff s).mp h) hn
  simp [build, this]

omit hF in
theorem build_forall2 {g : Nat → List V → V} :
    ∀ (as : List Nat) (xs : List V), (∀ a ∈ as, ¬ IsFn SP a) →
      (Forall2 (build SP g).dom as xs ↔ Forall2 (InDom SP) as xs)
  | [], [], _ => Iff.rfl
  | a :: as, x :: xs, h => by
    simp only [Forall2]
    rw [build_dom (h a (by simp)), build_forall2 as xs (fun b m => h b (by simp [m]))]
  | [], _ :: _, _ => Iff.rfl
  | _ :: _, [], _ => Iff.rfl

omit hF in
theorem elemSort_eq {s i e : Nat} (hs : SP.sig.sorts[s]? = some (.array i e)) : elemSort SP s = e := by
  simp [elemSort, hs]

/-- The model of a graph satisfies the laws of the sorts, when the graph's
    values are in the domains of the symbols' sorts. -/
theorem build_sound (g : Nat → List V → V)
    (hg1 : ∀ (k s : Nat) (as : List Nat) (r : Nat), SP.sig.decls[k]? = some s →
      SP.sig.sorts[s]? = some (.fn as r) → ∀ xs, Forall2 (InDom SP) as xs → InDom SP r (g k xs))
    (hg0 : ∀ k s, SP.sig.decls[k]? = some s → ¬ IsFn SP s → InDom SP s (g k [])) :
    (build SP g).Sound SP.sig := by
  have nf : ∀ {s : Nat} {so : SSort}, SP.sig.sorts[s]? = some so → (∀ as r, so ≠ .fn as r) → ¬ IsFn SP s :=
    fun h hs => not_isFn h hs
  refine ⟨?bool, ?int, ?real, ?bv, ?fn, ?select, ?store, ?ext, ?const⟩
  case bool =>
    intro s v hs
    rw [build_dom (nf hs (by simp))]
    constructor
    · intro h; cases h <;> (try (rename_i hl; have := lookup_user hF hl)) <;> simp_all
    · rintro ⟨b, rfl⟩; exact InDom.bool b hs
  case int =>
    intro s v hs
    rw [build_dom (nf hs (by simp))]
    constructor
    · intro h; cases h <;> (try (rename_i hl; have := lookup_user hF hl)) <;> simp_all
    · rintro ⟨k, rfl⟩; exact InDom.int k hs
  case real =>
    intro s v hs
    rw [build_dom (nf hs (by simp))]
    constructor
    · intro h; cases h <;> (try (rename_i hl; have := lookup_user hF hl)) <;> simp_all
    · rintro ⟨r, rfl⟩; exact InDom.real r hs
  case bv =>
    intro s w v hs
    rw [build_dom (nf hs (by simp))]
    constructor
    · intro h; cases h <;> (try (rename_i hl; have := lookup_user hF hl)) <;> simp_all
    · rintro ⟨k, rfl, h0, h1⟩; exact InDom.bv k hs h0 h1
  case fn =>
    intro s as r f xs hs hf hxs
    have ⟨ha, _, hr⟩ := hF.fn s as r hs
    rw [build_dom hr]
    have hfs : SP.isFn s = true := by simp [SProblem.isFn, hs]
    simp only [build, hfs, if_true, FnDom] at hf
    obtain ⟨k, hk, rfl⟩ := hf
    rw [build_forall2 as xs (fun a m => (ha a m).2)] at hxs
    have hsame := canon_same (SP := SP) g k
    have hargs : SP.fnArgs k = as := by simp [SProblem.fnArgs, hk, hs]
    show InDom SP r (g (canon SP g k) xs)
    rw [← hsame.2 xs (hargs ▸ hxs)]
    exact hg1 k s as r hk hs xs hxs
  case select =>
    intro s i e a x hs ha hx
    have ⟨hi, hin, he, hen⟩ := hF.array s i e hs
    rw [build_dom (nf hs (by simp))] at ha
    rw [build_dom hin] at hx
    rw [build_dom hen]
    obtain ⟨l, rfl, _, _, h2, _⟩ := dom_arr hF hs ha
    show InDom SP e ((look l x).getD (dflt SP (elemSort SP s)))
    rw [elemSort_eq hs]
    cases hl : look l x with
    | some v => exact h2 x v hl
    | none => exact dflt_dom hF he hen
  case store =>
    intro s i e a x v hs ha hx hv
    have ⟨hi, hin, he, hen⟩ := hF.array s i e hs
    have hsn := nf hs (by simp)
    rw [build_dom hsn] at ha ⊢
    rw [build_dom hin] at hx
    rw [build_dom hen] at hv
    obtain ⟨l, rfl, _, h1, h2, h3⟩ := dom_arr hF hs ha
    have hu := look_rep_update (SP := SP) s l x v
    refine ⟨?_, ?_⟩
    · show InDom SP s (.obj (.arr s (rep (update SP s l x v))))
      refine InDom.arr _ hs (by rw [hu]) ?_ ?_ ?_
      all_goals
        intro y w hy
        rw [hu] at hy
        simp only [update] at hy
        split at hy
        · rename_i hyx
          split at hy
          · cases hy
          · rename_i hvd; simp only [Option.some.injEq] at hy; subst hy; subst hyx
            first | exact hx | exact hv | exact (elemSort_eq hs ▸ hvd)
      · exact h1 y w hy
      · exact h2 y w hy
      · exact h3 y w hy
    · intro y _
      show (y = x → (look (rep (update SP s l x v)) y).getD (dflt SP (elemSort SP s)) = v) ∧
        (y ≠ x → (look (rep (update SP s l x v)) y).getD (dflt SP (elemSort SP s)) =
          (look l y).getD (dflt SP (elemSort SP s)))
      rw [hu]
      refine ⟨fun hyx => ?_, fun hyx => ?_⟩
      · simp only [update, hyx, if_true]
        split
        · rename_i hvd; simp [hvd]
        · rfl
      · simp [update, hyx]
  case ext =>
    intro s as r f f' hs hf hf' hagree
    rcases hs with hs | ⟨i, rfl, hs⟩
    · have hfs : SP.isFn s = true := by simp [SProblem.isFn, hs]
      simp only [build, hfs, if_true, FnDom] at hf hf'
      obtain ⟨k, hk, rfl⟩ := hf
      obtain ⟨k', hk', rfl⟩ := hf'
      have ha := (hF.fn s as r hs).1
      have hargs : SP.fnArgs k = as := by simp [SProblem.fnArgs, hk, hs]
      congr 2
      apply canon_eq
      refine ⟨by rw [hk, hk'], fun xs hxs => ?_⟩
      have hxs' : Forall2 (build SP g).dom as xs :=
        (build_forall2 as xs (fun a m => (ha a m).2)).mpr (hargs ▸ hxs)
      have e := hagree xs hxs'
      simp only [build] at e
      rw [(canon_same (SP := SP) g k).2 xs hxs, e, ← (canon_same (SP := SP) g k').2 xs]
      rw [fnArgs_same (hk.trans hk'.symm).symm]; exact hxs
    · have ⟨_, hin, _, _⟩ := hF.array s i r hs
      have hsn := nf hs (by simp)
      rw [build_dom hsn] at hf hf'
      obtain ⟨l, rfl, hr, h1, _, h3⟩ := dom_arr hF hs hf
      obtain ⟨l', rfl, hr', h1', _, h3'⟩ := dom_arr hF hs hf'
      suffices e : look l = look l' by rw [← hr, ← hr', e]
      funext y
      by_cases hy : InDom SP i y
      · have e := hagree [y] (by simp only [Forall2, and_true]; exact (build_dom hin).mpr hy)
        simp only [build] at e
        rw [elemSort_eq hs] at e
        cases h : look l y with
        | none =>
          cases h' : look l' y with
          | none => rfl
          | some w' => rw [h, h'] at e; exact absurd e.symm (h3' y w' h')
        | some w =>
          cases h' : look l' y with
          | none => rw [h, h'] at e; exact absurd e (h3 y w h)
          | some w' => rw [h, h'] at e; simp only [Option.getD_some] at e; rw [e]
      · have : ∀ (l : List (V × V)), (∀ x v, look l x = some v → InDom SP i x) → look l y = none := by
          intro l hl
          cases h : look l y with
          | none => rfl
          | some w => exact absurd (hl y w h) hy
        rw [this l h1, this l' h1']
  case const =>
    intro k s hk
    have hd : declSort SP k = s := by simp [declSort, List.getD_eq_getElem?_getD, hk]
    by_cases hfs : SP.isFn s = true
    · simp only [build, hd, hfs, if_true, FnDom]
      exact ⟨k, hk, rfl⟩
    · have hn : ¬ IsFn SP s := fun h => hfs ((isFn_iff s).mpr h)
      rw [build_dom hn]
      simp only [build, hd, Bool.not_eq_true] at hfs ⊢
      simp only [hfs, Bool.false_eq_true, if_false]
      exact hg0 k s hk hn

omit hF in
theorem forall2_iff {α β : Type} (r : α → β → Prop) : ∀ (as : List α) (xs : List β),
    Forall2 r as xs ↔ xs.length = as.length ∧ ∀ (i : Nat) a x, as[i]? = some a → xs[i]? = some x → r a x
  | [], [] => by simp [Forall2]
  | [], _ :: _ => by simp [Forall2]
  | _ :: _, [] => by simp [Forall2]
  | a :: as, x :: xs => by
    simp only [Forall2, List.length_cons, Nat.add_right_cancel_iff]
    rw [forall2_iff r as xs]
    constructor
    · rintro ⟨h0, hl, h⟩
      refine ⟨hl, fun i b y hb hy => ?_⟩
      cases i with
      | zero => simp at hb hy; subst hb; subst hy; exact h0
      | succ i => exact h i b y (by simpa using hb) (by simpa using hy)
    · rintro ⟨hl, h⟩
      exact ⟨h 0 a x rfl rfl, hl, fun i b y hb hy => h (i + 1) b y (by simpa using hb) (by simpa using hy)⟩

/-- What the model needs of the datatypes (`SProblem.dtSymsOk`): their sorts
    distinct, the sorts of their symbols, and each symbol with one role. -/
structure DtFacts (SP : SProblem) : Prop where
  lookup : ∀ d cs, (d, cs) ∈ SP.datatypes → SP.datatypes.lookup d = some cs
  ctor : ∀ d cs C T Ss, (d, cs) ∈ SP.datatypes → (C, T, Ss) ∈ cs →
    ∃ sC, SP.sig.decls[C]? = some sC ∧ (SP.fnArgs C).length = Ss.length ∧
      (Ss = [] → sC = d) ∧ (Ss ≠ [] → SP.sig.sorts[sC]? = some (.fn (SP.fnArgs C) d))
  tester : ∀ d cs C T Ss, (d, cs) ∈ SP.datatypes → (C, T, Ss) ∈ cs →
    ∃ sT b, SP.sig.decls[T]? = some sT ∧ SP.sig.sorts[sT]? = some (.fn [d] b) ∧ SP.sig.sorts[b]? = some .bool
  sel : ∀ d cs C T Ss (i S : Nat), (d, cs) ∈ SP.datatypes → (C, T, Ss) ∈ cs → Ss[i]? = some S →
    ∃ sS a, SP.sig.decls[S]? = some sS ∧ SP.sig.sorts[sS]? = some (.fn [d] a) ∧ (SP.fnArgs C)[i]? = some a
  ctorUniq : ∀ d cs C T Ss d' cs' T' Ss', (d, cs) ∈ SP.datatypes → (C, T, Ss) ∈ cs →
    (d', cs') ∈ SP.datatypes → (C, T', Ss') ∈ cs' → d = d' ∧ T = T' ∧ Ss = Ss'
  testerUniq : ∀ k C C', TesterOf SP k C → TesterOf SP k C' → C = C'
  selUniq : ∀ k C i C' i', SelOf SP k C i → SelOf SP k C' i' → C = C' ∧ i = i'
  ctorNotTester : ∀ k C, IsCtor SP k → ¬ TesterOf SP k C
  ctorNotSel : ∀ k C i, IsCtor SP k → ¬ SelOf SP k C i
  testerNotSel : ∀ k C C' i, TesterOf SP k C → ¬ SelOf SP k C' i
  /-- A datatype's symbol is not a definition's. -/
  notDef : ∀ k, (IsCtor SP k ∨ (∃ C, TesterOf SP k C) ∨ ∃ C i, SelOf SP k C i) → defIdx SP k = none

variable (hD : DtFacts SP)
include hD

omit hF hD in
theorem resSort_fn {k s : Nat} {as : List Nat} {r : Nat} (hk : SP.sig.decls[k]? = some s)
    (hs : SP.sig.sorts[s]? = some (.fn as r)) : resSort SP k = r := by
  have : declSort SP k = s := by simp [declSort, List.getD_eq_getElem?_getD, hk]
  simp [resSort, this, hs]

omit hF hD in
theorem resSort_nfn {k s : Nat} (hk : SP.sig.decls[k]? = some s) (hn : ¬ IsFn SP s) : resSort SP k = s := by
  have : declSort SP k = s := by simp [declSort, List.getD_eq_getElem?_getD, hk]
  unfold resSort; rw [this]
  split
  · rename_i as r e; exact absurd ⟨as, r, e⟩ hn
  · rfl

omit hF hD in
theorem fnArgs_of {k s : Nat} {as : List Nat} {r : Nat} (hk : SP.sig.decls[k]? = some s)
    (hs : SP.sig.sorts[s]? = some (.fn as r)) : SP.fnArgs k = as := by
  simp [SProblem.fnArgs, hk, hs]

/-- A constructor term of a datatype's constructor, on arguments in the
    domains of its fields, is in the datatype's domain. -/
theorem ctor_dom {d cs C T Ss} (hd : (d, cs) ∈ SP.datatypes) (hc : (C, T, Ss) ∈ cs) {xs : List V}
    (hxs : Forall2 (InDom SP) (SP.fnArgs C) xs) : InDom SP d (.obj (.ctor C xs)) := by
  rw [forall2_iff] at hxs
  exact InDom.ctor xs (hD.lookup d cs hd) hc hxs.1 hxs.2

/-- A value of a datatype is a constructor term on values of its fields. -/
theorem dom_ctor {d cs} (hd : (d, cs) ∈ SP.datatypes) {v : V} (h : InDom SP d v) :
    ∃ C T Ss xs, (C, T, Ss) ∈ cs ∧ v = .obj (.ctor C xs) ∧ Forall2 (InDom SP) (SP.fnArgs C) xs := by
  have hu := hF.dt d cs hd
  cases h with
  | ctor xs hl hc hlen hx =>
    rw [hD.lookup d cs hd] at hl; cases hl
    exact ⟨_, _, _, xs, hc, rfl, (forall2_iff _ _ _).mpr ⟨hlen, hx⟩⟩
  | atom _ hl => rw [hD.lookup d cs hd] at hl; cases hl
  | arr _ hs _ _ _ _ => rw [hu] at hs; cases hs
  | bool _ hs => rw [hu] at hs; cases hs
  | int _ hs => rw [hu] at hs; cases hs
  | real _ hs => rw [hu] at hs; cases hs
  | bv _ hs _ _ => rw [hu] at hs; cases hs

/-! ## Stages -/

omit hF hD in
theorem gr_agree {j n k : Nat} (hk : depth SP k ≤ j) (hjn : j ≤ n) : gr SP j k = gr SP n k := by
  funext xs
  unfold gr
  cases h : defIdx SP k with
  | none => rfl
  | some i =>
    have : i + 1 ≤ j := by simpa [depth, h] using hk
    simp [show i < j by omega, show i < n by omega]

omit hF hD in
theorem canon_agree {g g' : Nat → List V → V} {m k : Nat} (hg : ∀ c, depth SP c ≤ m → g c = g' c)
    (hk : depth SP k ≤ m) : canon SP g k = canon SP g' k := by
  have key : ∀ {g g' : Nat → List V → V}, (∀ c, depth SP c ≤ m → g c = g' c) → ∀ j,
      (Same SP g k j ∧ ∀ j', Same SP g k j' → depth SP j ≤ depth SP j') →
      (Same SP g' k j ∧ ∀ j', Same SP g' k j' → depth SP j ≤ depth SP j') := by
    intro g g' hg j ⟨hs, hmin⟩
    have hj : depth SP j ≤ m := Nat.le_trans (hmin k (same_refl g k)) hk
    have sameIff : ∀ j', depth SP j' ≤ m → (Same SP g k j' ↔ Same SP g' k j') := by
      intro j' hj'
      unfold Same; rw [hg k hk, hg j' hj']
    refine ⟨(sameIff j hj).mp hs, fun j' hs' => ?_⟩
    by_cases hj' : depth SP j' ≤ m
    · exact hmin j' ((sameIff j' hj').mpr hs')
    · omega
  unfold canon
  congr 1
  funext j
  exact propext ⟨key hg j, key (fun c hc => (hg c hc).symm) j⟩

omit hF hD in
theorem build_const_agree {g g' : Nat → List V → V} {m k : Nat} (hg : ∀ c, depth SP c ≤ m → g c = g' c)
    (hk : depth SP k ≤ m) : (build SP g).const k = (build SP g').const k := by
  simp only [build, canon_agree hg hk, hg k hk]

omit hF hD in
theorem build_app_agree {g g' : Nat → List V → V} {h : V} (hh : ∀ c, h = .obj (.fn c) → g c = g' c)
    (xs : List V) : (build SP g).app h xs = (build SP g').app h xs := by
  unfold build
  dsimp only
  split <;> simp_all

omit hF hD in
theorem InDom.not_fn {s : Nat} {v : V} (h : InDom SP s v) (c : Nat) : v ≠ .obj (.fn c) := by
  cases h <;> simp

omit hF hD in
theorem lookup_zip_forall2 {P : Nat → V → Prop} (f : Nat → Nat) :
    ∀ (ps : List Nat) (vs : List V) (k : Nat) (v : V),
      Forall2 P (ps.map f) vs → (ps.zip vs).lookup k = some v → P (f k) v
  | [], _, _, _, _, h => by simp at h
  | _ :: _, [], _, _, h, _ => by simp [Forall2] at h
  | p :: ps, x :: xs, k, v, h, hl => by
    simp only [List.map_cons, Forall2] at h
    simp only [List.zip_cons_cons, List.lookup_cons] at hl
    split at hl
    · rename_i he; simp only [beq_iff_eq] at he; subst he
      simp only [Option.some.injEq] at hl; subst hl; exact h.1
    · exact lookup_zip_forall2 f ps xs k v h.2 hl

omit hF hD in
theorem sound_bind {M : Surf.Model Rat Code} {sig : SSig} (hM : M.Sound sig) {ps : List Nat} {vs : List V}
    (hps : Forall2 M.dom (ps.map fun p => sig.decls.getD p 0) vs) : (bindM M ps vs).Sound sig := by
  refine ⟨hM.bool, hM.int, hM.real, hM.bv, hM.fn, hM.select, hM.store, hM.ext, ?_⟩
  intro k s hk
  show M.dom s (((ps.zip vs).lookup k).getD (M.const k))
  cases hl : (ps.zip vs).lookup k with
  | none => exact hM.const k s hk
  | some v =>
    have := lookup_zip_forall2 (P := M.dom) (fun p => sig.decls.getD p 0) ps vs k v hps hl
    simpa [List.getD_eq_getElem?_getD, hk] using this

omit hF hD in
theorem evalNode_interp {I J : Surf.Interp Rat Code} (hst : I.store = J.store) (hdz : I.divZero = J.divZero)
    (hid : I.idivZero = J.idivZero) (him : I.imodZero = J.imodZero) (v : List V) (n : SNode)
    (hc : ∀ k, n = .const k → I.const k = J.const k)
    (ha : ∀ f args, n = .app f args → I.app (get v f) (args.map (get v)) = J.app (get v f) (args.map (get v)))
    (hs : ∀ a i, n = .select a i → I.app (get v a) [get v i] = J.app (get v a) [get v i]) :
    evalNode I v n = evalNode J v n := by
  cases n <;> simp only [Surf.evalNode, hst, hdz, hid, him] <;> simp_all

omit hF hD in
/-- Two interpretations give a table the same values when they agree on its
    constants, and on the functions it applies. -/
theorem val_interp {I J : Surf.Interp Rat Code} {nodes : List SNode} (hw : Surf.wellFormed nodes = true)
    (hst : I.store = J.store) (hdz : I.divZero = J.divZero)
    (hid : I.idivZero = J.idivZero) (him : I.imodZero = J.imodZero)
    (hc : ∀ (b k : Nat), nodes[b]? = some (SNode.const k) → I.const k = J.const k)
    (ha : ∀ (b f : Nat) (args : List Nat), nodes[b]? = some (SNode.app f args) → ∀ xs, I.app (Surf.val J nodes f) xs = J.app (Surf.val J nodes f) xs)
    (hs : ∀ (b a i : Nat), nodes[b]? = some (SNode.select a i) → ∀ xs, I.app (Surf.val J nodes a) xs = J.app (Surf.val J nodes a) xs) :
    ∀ i, i < nodes.length → Surf.val I nodes i = Surf.val J nodes i := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
  intro hi
  obtain ⟨n, hn⟩ : ∃ n, nodes[i]? = some n := ⟨nodes[i], List.getElem?_eq_getElem hi⟩
  have hch : ∀ j ∈ n.children, j < i := by
    have := List.all_eq_true.mp hw i (List.mem_range.mpr hi)
    rw [Tab.at_eq, hn] at this; simpa using this
  rw [Surf.val_node hw hn, Surf.val_node hw hn]
  rw [Surf.evalNode_congr I n (v2 := Surf.values J nodes) (fun j m => ih j (hch j m) (Nat.lt_trans (hch j m) hi))]
  refine evalNode_interp hst hdz hid him _ n ?_ ?_ ?_
  · intro k e; subst e; exact hc i k hn
  · intro f args e; subst e; exact ha i f args hn _
  · intro a x e; subst e; exact hs i a x hn _

/-! ## The symbols that are not definitions -/

omit hD in
/-- An integer body gives values of a real symbol (`SProblem.resOk`). -/
theorem InDom.widen {s res : Nat} {v : V} (hr : SP.resOk s res = true) (h : InDom SP res v) : InDom SP s v := by
  unfold SProblem.resOk at hr
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, SSig.is] at hr
  rcases hr with rfl | ⟨hs, hi⟩
  · exact h
  · cases h with
    | int k _ => exact InDom.real _ hs
    | bool _ h' => rw [hi] at h'; cases h'
    | real _ h' => rw [hi] at h'; cases h'
    | bv _ h' _ _ => rw [hi] at h'; cases h'
    | atom h' _ => rw [hi] at h'; cases h'
    | ctor _ hl _ _ _ => have := lookup_user hF hl; rw [hi] at this; cases this
    | arr _ h' _ _ _ _ => rw [hi] at h'; cases h'

omit hD in
theorem dflt_res {k s : Nat} {as : List Nat} {r : Nat} (hk : SP.sig.decls[k]? = some s)
    (hs : SP.sig.sorts[s]? = some (.fn as r)) : InDom SP r (dflt SP (resSort SP k)) := by
  rw [resSort_fn hk hs]
  have := hF.fn s as r hs
  exact dflt_dom hF this.2.1 this.2.2

omit hD in
theorem dflt_res0 {k s : Nat} (hk : SP.sig.decls[k]? = some s) (hn : ¬ IsFn SP s) :
    InDom SP s (dflt SP (resSort SP k)) := by
  rw [resSort_nfn hk hn]
  exact dflt_dom hF (hF.decls k s hk) hn

/-- A symbol of a function sort that is not a definition gives values of its
    result sort. -/
theorem baseApp_dom1 {k s : Nat} {as : List Nat} {r : Nat} (hk : SP.sig.decls[k]? = some s)
    (hs : SP.sig.sorts[s]? = some (.fn as r)) (xs : List V) (hx : Forall2 (InDom SP) as xs) :
    InDom SP r (baseApp SP k xs) := by
  unfold baseApp
  by_cases hc : IsCtor SP k
  · rw [if_pos hc]
    obtain ⟨d, cs, T, Ss, hd, hcs⟩ := hc
    obtain ⟨sC, hC, _, h0, h1⟩ := hD.ctor d cs k T Ss hd hcs
    rw [hk] at hC; cases hC
    by_cases hSs : Ss = []
    · have := hF.dt d cs hd; rw [← h0 hSs, hs] at this; cases this
    · rw [h1 hSs] at hs; cases hs
      exact ctor_dom hF hD hd hcs hx
  rw [if_neg hc]
  by_cases ht : ∃ C, TesterOf SP k C
  · rw [dif_pos ht]
    obtain ⟨C, d, cs, Ss, hd, hcs⟩ := ht
    obtain ⟨sT, b, hT, hsT, hb⟩ := hD.tester d cs C k Ss hd hcs
    rw [hk] at hT; cases hT
    rw [hs] at hsT; cases hsT
    split <;> exact InDom.bool _ hb
  rw [dif_neg ht]
  by_cases hl : ∃ C i, SelOf SP k C i
  · rw [dif_pos hl]
    obtain ⟨C, i, d, cs, T, Ss, hd, hcs, hSi⟩ := id hl
    obtain ⟨sS, a, hS, hsS, ha⟩ := hD.sel d cs C T Ss i k hd hcs hSi
    rw [hk] at hS; cases hS
    rw [hs] at hsS; cases hsS
    have hdf := dflt_res hF hk hs
    split
    · rename_i C' ys
      split
      · rename_i hC'
        subst hC'
        obtain ⟨d', cs', T', Ss', hd', hcs', hSi'⟩ := hl.choose_spec.choose_spec
        obtain ⟨sS', a', hS', hsS', ha'⟩ := hD.sel d' cs' _ T' Ss' _ k hd' hcs' hSi'
        rw [hk] at hS'; cases hS'
        rw [hs] at hsS'; cases hsS'
        simp only [Forall2, and_true] at hx
        obtain ⟨C'', T'', Ss'', xs', _, he, hxs'⟩ := dom_ctor hF hD hd hx
        simp only [Val.obj.injEq, Code.ctor.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        cases hy : ys[hl.choose_spec.choose]? with
        | none => simpa using hdf
        | some y =>
          simp only [Option.getD_some]
          exact ((forall2_iff _ _ _).mp hxs').2 _ _ y ha' hy
      · exact hdf
    · exact hdf
  rw [dif_neg hl]
  exact dflt_res hF hk hs

/-- A symbol of another sort that is not a definition has a value of its
    sort. -/
theorem baseApp_dom0 {k s : Nat} (hk : SP.sig.decls[k]? = some s) (hn : ¬ IsFn SP s) :
    InDom SP s (baseApp SP k []) := by
  unfold baseApp
  by_cases hc : IsCtor SP k
  · rw [if_pos hc]
    obtain ⟨d, cs, T, Ss, hd, hcs⟩ := hc
    obtain ⟨sC, hC, hlen, h0, h1⟩ := hD.ctor d cs k T Ss hd hcs
    rw [hk] at hC; cases hC
    by_cases hSs : Ss = []
    · rw [h0 hSs]
      subst hSs
      have : SP.fnArgs k = [] := List.eq_nil_of_length_eq_zero hlen
      exact ctor_dom hF hD hd hcs (by rw [this]; trivial)
    · exact absurd ⟨_, _, h1 hSs⟩ hn
  rw [if_neg hc]
  by_cases ht : ∃ C, TesterOf SP k C
  · obtain ⟨C, d, cs, Ss, hd, hcs⟩ := ht
    obtain ⟨sT, b, hT, hsT, _⟩ := hD.tester d cs C k Ss hd hcs
    rw [hk] at hT; cases hT
    exact absurd ⟨_, _, hsT⟩ hn
  rw [dif_neg ht]
  by_cases hl : ∃ C i, SelOf SP k C i
  · obtain ⟨C, i, d, cs, T, Ss, hd, hcs, hSi⟩ := hl
    obtain ⟨sS, a, hS, hsS, _⟩ := hD.sel d cs C T Ss i k hd hcs hSi
    rw [hk] at hS; cases hS
    exact absurd ⟨_, _, hsS⟩ hn
  rw [dif_neg hl]
  exact dflt_res0 hF hk hn

/-! ## The definitions -/

/-- What the model needs of the `j`-th definition `d` (`SProblem.defOk`). -/
structure DefOk (SP : SProblem) (j : Nat) (d : SDef) : Prop where
  idx : defIdx SP d.sym = some j
  wf : Surf.wellFormed d.nodes = true
  typed : Surf.typed SP.sig d.nodes d.sortOf = true
  root : d.root < d.nodes.length
  resNotFn : ¬ IsFn SP (d.sortOf.getD d.root 0)
  decl : ∃ s, SP.sig.decls[d.sym]? = some s ∧
    (d.params = [] → SP.resOk s (d.sortOf.getD d.root 0) = true) ∧
    (d.params ≠ [] → ∃ r, SP.sig.sorts[s]? = some (.fn (d.params.map fun p => SP.sig.decls.getD p 0) r) ∧
      SP.resOk r (d.sortOf.getD d.root 0) = true)
  params : ∀ p ∈ d.params, p < SP.sig.decls.length ∧ ¬ IsFn SP (SP.sig.decls.getD p 0)
  fnConst : ∀ (b : Nat) (n : SNode), d.nodes[b]? = some n → IsFn SP (d.sortOf.getD b 0) → ∃ k, n = .const k
  consts : ∀ (b k : Nat), d.nodes[b]? = some (SNode.const k) → depth SP k ≤ j

/-- What the model needs of the definitions (`SProblem.defsOk`). -/
structure DefFacts (SP : SProblem) : Prop where
  defs : ∀ j d, SP.defs[j]? = some d → DefOk SP j d
  sym : ∀ k j, defIdx SP k = some j → ∃ d, SP.defs[j]? = some d ∧ d.sym = k

omit hF hD in
theorem stage_dom {n s : Nat} {v : V} (hn : ¬ IsFn SP s) : (stage SP n).dom s v ↔ InDom SP s v := by
  rw [stage_eq]; exact build_dom hn

omit hD in
theorem stage_forall2 {n : Nat} (as : List Nat) (xs : List V) (h : ∀ a ∈ as, ¬ IsFn SP a) :
    Forall2 (stage SP n).dom as xs ↔ Forall2 (InDom SP) as xs := by
  rw [stage_eq]; exact build_forall2 as xs h

omit hD in
/-- A definition's body, in a sound stage, has a value of its sort. -/
theorem defVal_dom {j : Nat} {d : SDef} (hM : (stage SP j).Sound SP.sig) (hd : SP.defs[j]? = some d)
    (ho : DefOk SP j d) {xs : List V} (hxs : Forall2 (InDom SP) (d.params.map fun p => SP.sig.decls.getD p 0) xs) :
    InDom SP (d.sortOf.getD d.root 0) (defVal SP (stage SP j) j xs) := by
  have hxs' := (stage_forall2 hF (n := j) _ xs (by
    intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact (ho.params p hp).2)).mpr hxs
  have := Surf.val_dom (sound_bind hM hxs') ho.wf ho.typed d.root ho.root
  have hr : ¬ IsFn SP (d.sortOf[d.root]?.getD 0) := by
    rw [← List.getD_eq_getElem?_getD]; exact ho.resNotFn
  unfold defVal; rw [hd, List.getD_eq_getElem?_getD]
  exact (stage_dom hr).mp this

variable (hE : DefFacts SP)
include hE

/-- Every stage satisfies the laws of the sorts. -/
theorem stage_sound : ∀ n, (stage SP n).Sound SP.sig := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  rw [stage_eq]
  refine build_sound hF (gr SP n) ?_ ?_
  · intro k s as r hk hs xs hxs
    unfold gr
    cases hi : defIdx SP k with
    | none => exact baseApp_dom1 hF hD hk hs xs hxs
    | some j =>
      dsimp only
      by_cases hj : j < n
      · rw [if_pos hj]
        obtain ⟨d, hd, rfl⟩ := hE.sym k j hi
        have ho := hE.defs j d hd
        obtain ⟨s', hs', h0, h1⟩ := ho.decl
        rw [hk] at hs'; cases hs'
        by_cases hp : d.params = []
        · have := h0 hp
          have hn := ho.resNotFn
          unfold SProblem.resOk at this
          simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, SSig.is] at this
          rcases this with rfl | ⟨hr, _⟩
          · exact absurd ⟨_, _, hs⟩ hn
          · rw [hs] at hr; cases hr
        · obtain ⟨r', hr', hres⟩ := h1 hp
          rw [hs] at hr'; cases hr'
          exact InDom.widen hF hres (defVal_dom hF (ih j hj) hd ho hxs)
      · rw [if_neg hj]; exact dflt_res hF hk hs
  · intro k s hk hn
    unfold gr
    cases hi : defIdx SP k with
    | none => exact baseApp_dom0 hF hD hk hn
    | some j =>
      dsimp only
      by_cases hj : j < n
      · rw [if_pos hj]
        obtain ⟨d, hd, rfl⟩ := hE.sym k j hi
        have ho := hE.defs j d hd
        obtain ⟨s', hs', h0, h1⟩ := ho.decl
        rw [hk] at hs'; cases hs'
        by_cases hp : d.params = []
        · have hx : Forall2 (InDom SP) (d.params.map fun p => SP.sig.decls.getD p 0) [] := by
            rw [hp]; trivial
          exact InDom.widen hF (h0 hp) (defVal_dom hF (ih j hj) hd ho hx)
        · obtain ⟨r', hr', _⟩ := h1 hp
          exact absurd ⟨_, _, hr'⟩ hn
      · rw [if_neg hj]; exact dflt_res0 hF hk hn

omit hF hD hE in
theorem mem_of_lookup_zip : ∀ (ps : List Nat) (vs : List V) (k : Nat) (v : V),
    (ps.zip vs).lookup k = some v → k ∈ ps
  | [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | p :: ps, x :: xs, k, v, h => by
    simp only [List.zip_cons_cons, List.lookup_cons] at h
    split at h
    · rename_i he; simp only [beq_iff_eq] at he; subst he; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_lookup_zip ps xs k v h)

omit hF hD hE in
theorem typed_const {sig : SSig} {nodes : List SNode} {sortOf : List Nat} (ht : Surf.typed sig nodes sortOf = true)
    {b k : Nat} (hb : nodes[b]? = some (SNode.const k)) : sig.decls[k]? = some (sortOf.getD b 0) := by
  have hi : b < nodes.length := by
    rcases Nat.lt_or_ge b nodes.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hb; cases hb
  simp only [Surf.typed, Tab.at_eq, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at ht
  have hn := ht.2 b hi
  rw [hb] at hn
  simpa [Surf.nodeTyped, List.getD_eq_getElem?_getD] using hn

omit hF hD hE in
theorem stage_store (j n : Nat) : (stage SP j).store = (stage SP n).store := by
  rw [stage_eq, stage_eq]; rfl

omit hF hD hE in
theorem stage_zero (j n : Nat) : (stage SP j).divZero = (stage SP n).divZero ∧
    (stage SP j).idivZero = (stage SP n).idivZero ∧ (stage SP j).imodZero = (stage SP n).imodZero := by
  rw [stage_eq, stage_eq]; exact ⟨rfl, rfl, rfl⟩

/-- A definition's body has the same value at every later stage: it uses only
    the symbols of the definitions before it, whose graphs and canonical
    symbols stay. -/
theorem body_stable {j n : Nat} (hjn : j ≤ n) {d : SDef} (ho : DefOk SP j d) {vs : List V}
    (hvs : Forall2 (InDom SP) (d.params.map fun p => SP.sig.decls.getD p 0) vs) :
    Surf.val ((stage SP j).toInterp.bind d.params vs) d.nodes d.root =
      Surf.val ((stage SP n).toInterp.bind d.params vs) d.nodes d.root := by
  have hg : ∀ c, depth SP c ≤ j → gr SP j c = gr SP n c := fun c hc => gr_agree hc hjn
  have hpn : ∀ a ∈ d.params.map (fun p => SP.sig.decls.getD p 0), ¬ IsFn SP a := by
    intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact (ho.params p hp).2
  have hMn := sound_bind (stage_sound hF hD hE n) ((stage_forall2 hF (n := n) _ vs hpn).mpr hvs)
  -- the functions a node can take, of the symbols before the definition
  have hfn : ∀ f c, f < d.nodes.length →
      Surf.val ((stage SP n).toInterp.bind d.params vs) d.nodes f = .obj (.fn c) → depth SP c ≤ j := by
    intro f c hf he
    by_cases hs : IsFn SP (d.sortOf.getD f 0)
    · obtain ⟨n', hn'⟩ : ∃ n', d.nodes[f]? = some n' := ⟨d.nodes[f], List.getElem?_eq_getElem hf⟩
      obtain ⟨k, rfl⟩ := ho.fnConst f n' hn' hs
      have hk := typed_const ho.typed hn'
      rw [Surf.val_node ho.wf hn'] at he
      simp only [Surf.evalNode, Surf.Interp.bind] at he
      cases hl : (d.params.zip vs).lookup k with
      | some v =>
        have hm := mem_of_lookup_zip _ _ _ _ hl
        have := (ho.params k hm).2
        rw [List.getD_eq_getElem?_getD, hk] at this
        exact absurd hs (by simpa using this)
      | none =>
        rw [hl] at he
        simp only [Option.getD_none, stage_eq, build] at he
        have hfk : SP.isFn (declSort SP k) = true := by
          rw [isFn_iff]; simpa [declSort, List.getD_eq_getElem?_getD, hk] using hs
        rw [if_pos hfk] at he
        simp only [Val.obj.injEq, Code.fn.injEq] at he
        subst he
        exact Nat.le_trans (canon_depth _ k) (ho.consts f k hn')
    · have := Surf.val_dom hMn ho.wf ho.typed f hf
      rw [← List.getD_eq_getElem?_getD] at this
      have := (stage_dom hs).mp this
      exact absurd he (InDom.not_fn this c)
  have happ : ∀ f, f < d.nodes.length → ∀ xs,
      ((stage SP j).toInterp.bind d.params vs).app (Surf.val ((stage SP n).toInterp.bind d.params vs) d.nodes f) xs =
        ((stage SP n).toInterp.bind d.params vs).app (Surf.val ((stage SP n).toInterp.bind d.params vs) d.nodes f) xs := by
    intro f hf xs
    show (stage SP j).app _ xs = (stage SP n).app _ xs
    have := build_app_agree (SP := SP) (fun c he => hg c (hfn f c hf he)) xs
    rw [← stage_eq SP j, ← stage_eq SP n] at this
    exact this
  have hlt : ∀ (b : Nat) (x : SNode), d.nodes[b]? = some x → ∀ c ∈ x.children, c < d.nodes.length := by
    intro b x hb c hc
    have hi : b < d.nodes.length := by
      rcases Nat.lt_or_ge b d.nodes.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hb; cases hb
    have := List.all_eq_true.mp ho.wf b (List.mem_range.mpr hi)
    rw [Tab.at_eq, hb] at this
    have h' : ∀ c ∈ x.children, c < b := by simpa using this
    exact Nat.lt_trans (h' c hc) hi
  have hz := stage_zero (SP := SP) j n
  refine val_interp (I := (stage SP j).toInterp.bind d.params vs) (J := (stage SP n).toInterp.bind d.params vs)
    ho.wf ?_ hz.1 hz.2.1 hz.2.2 ?_ ?_ ?_ d.root ho.root
  · show (stage SP j).store = (stage SP n).store; exact stage_store j n
  · intro b k hb
    show ((d.params.zip vs).lookup k).getD ((stage SP j).const k) = ((d.params.zip vs).lookup k).getD ((stage SP n).const k)
    rw [stage_eq, stage_eq, build_const_agree hg (ho.consts b k hb)]
  · intro b f args hb xs
    exact happ f (hlt b (.app f args) hb f (by simp [SNode.children])) xs
  · intro b a i hb xs
    exact happ a (hlt b (.select a i) hb a (by simp [SNode.children])) xs

omit hF hD hE in
theorem stage_const (n k : Nat) : (stage SP n).const k =
    if SP.isFn (declSort SP k) then .obj (.fn (canon SP (gr SP n) k)) else gr SP n k [] := by
  rw [stage_eq]; rfl

omit hF hD hE in
theorem stage_app_fn (n c : Nat) (xs : List V) : (stage SP n).app (.obj (.fn c)) xs = gr SP n c xs := by
  rw [stage_eq]; rfl

omit hF hD hE in
theorem resOk_nfn {s res : Nat} (hr : SP.resOk s res = true) (hn : ¬ IsFn SP res) : ¬ IsFn SP s := by
  unfold SProblem.resOk at hr
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, SSig.is] at hr
  rcases hr with rfl | ⟨hs, _⟩
  · exact hn
  · exact not_isFn hs (by simp)

omit hF hD hE in
theorem declSort_of {k s : Nat} (hk : SP.sig.decls[k]? = some s) : declSort SP k = s := by
  simp [declSort, List.getD_eq_getElem?_getD, hk]

/-- The definitions hold in the last stage. -/
theorem defs_hold : ∀ d ∈ SP.defs, d.Holds SP.sig (stage SP SP.defs.length) := by
  intro d hdm
  obtain ⟨j, hj, hd⟩ : ∃ j, j < SP.defs.length ∧ SP.defs[j]? = some d := by
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem hdm
    exact ⟨j, hj, by rw [List.getElem?_eq_getElem hj, e]⟩
  have ho := hE.defs j d hd
  intro vs hvs
  have hpn : ∀ a ∈ d.params.map (fun p => SP.sig.decls.getD p 0), ¬ IsFn SP a := by
    intro a ha; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha; exact (ho.params p hp).2
  have hvs' := (stage_forall2 hF (n := SP.defs.length) _ vs hpn).mp hvs
  rw [← body_stable hF hD hE (Nat.le_of_lt hj) ho hvs']
  have hgr : ∀ xs, gr SP SP.defs.length d.sym xs =
      Surf.val ((stage SP j).toInterp.bind d.params xs) d.nodes d.root := by
    intro xs; simp only [gr, ho.idx, if_pos hj, defVal, hd]
  obtain ⟨s, hs, h0, h1⟩ := ho.decl
  split
  · rename_i hp
    have hv : vs = [] := by
      rw [hp] at hvs; cases vs with
      | nil => rfl
      | cons _ _ => simp [Forall2] at hvs
    subst hv
    have hnf : SP.isFn (declSort SP d.sym) = false := by
      rw [declSort_of hs]
      cases e : SP.isFn s
      · rfl
      · exact absurd ((isFn_iff s).mp e) (resOk_nfn (h0 hp) ho.resNotFn)
    rw [stage_const, hnf, if_neg (by simp), hgr]
  · rename_i hp
    obtain ⟨r, hr, _⟩ := h1 hp
    have hf : SP.isFn (declSort SP d.sym) = true := by
      rw [declSort_of hs, isFn_iff]; exact ⟨_, _, hr⟩
    rw [stage_const, if_pos hf, stage_app_fn, ← hgr]
    have hsame := canon_same (SP := SP) (gr SP SP.defs.length) d.sym
    exact (hsame.2 vs (by rw [fnArgs_of hs hr]; exact hvs')).symm

/-! ## The datatype laws -/

omit hD hE in
theorem fnArgs_nfn (C : Nat) : ∀ a ∈ SP.fnArgs C, ¬ IsFn SP a := by
  intro a ha
  unfold SProblem.fnArgs at ha
  cases hC : SP.sig.decls[C]? with
  | none => simp [hC] at ha
  | some s =>
    cases hs : SP.sig.sorts[s]? with
    | none => simp [hC, hs] at ha
    | some so =>
      cases so <;> simp [hC, hs] at ha
      exact ((hF.fn s _ _ hs).1 a ha).2

omit hF hD hE in
theorem argSorts_eq (C : Nat) : SP.argSorts C = SP.fnArgs C ∨ ∃ s i e, SP.sig.decls[C]? = some s ∧
    SP.sig.sorts[s]? = some (.array i e) := by
  unfold SProblem.argSorts SProblem.fnArgs
  cases hC : SP.sig.decls[C]? with
  | none => simp
  | some s =>
    simp only
    cases hs : SP.sig.sorts[s]? with
    | none => simp
    | some so => cases so <;> simp [lowerSort, hs]

omit hE in
theorem argSorts_ctor {d cs C T Ss} (hd : (d, cs) ∈ SP.datatypes) (hc : (C, T, Ss) ∈ cs) :
    SP.argSorts C = SP.fnArgs C := by
  rcases argSorts_eq C with h | ⟨s, i, e, hs, ha⟩
  · exact h
  · obtain ⟨sC, hC, _, h0, h1⟩ := hD.ctor d cs C T Ss hd hc
    rw [hs] at hC; cases hC
    by_cases hSs : Ss = []
    · have := hF.dt d cs hd; rw [← h0 hSs, ha] at this; cases this
    · rw [h1 hSs] at ha; cases ha

omit hF hE in
theorem baseApp_tester {k C : Nat} (h : TesterOf SP k C) (C' : Nat) (ys : List V) :
    baseApp SP k [.obj (.ctor C' ys)] = .bool (decide (C' = C)) := by
  have hn : ¬ IsCtor SP k := fun hc => hD.ctorNotTester k C hc h
  have he : ∃ C, TesterOf SP k C := ⟨C, h⟩
  unfold baseApp
  rw [if_neg hn, dif_pos he]
  rw [hD.testerUniq k _ C he.choose_spec h]

omit hF hE in
theorem baseApp_sel {k C i : Nat} (h : SelOf SP k C i) (ys : List V) :
    baseApp SP k [.obj (.ctor C ys)] = (ys[i]?).getD (dflt SP (resSort SP k)) := by
  have hn : ¬ IsCtor SP k := fun hc => hD.ctorNotSel k C i hc h
  have ht : ¬ ∃ C, TesterOf SP k C := fun ⟨C', h'⟩ => hD.testerNotSel k C' C i h' h
  have he : ∃ C i, SelOf SP k C i := ⟨C, i, h⟩
  obtain ⟨e1, e2⟩ := hD.selUniq k _ _ C i he.choose_spec.choose_spec h
  unfold baseApp
  rw [if_neg hn, dif_neg ht, dif_pos he]
  simp only
  rw [if_pos e1.symm]
  congr 2

omit hF hE in
theorem gr_dt {k : Nat} (h : IsCtor SP k ∨ (∃ C, TesterOf SP k C) ∨ ∃ C i, SelOf SP k C i) (n : Nat) :
    gr SP n k = baseApp SP k := by
  funext xs; simp only [gr, hD.notDef k h]

omit hF hD hE in
/-- Applying a symbol of a function sort is its graph, on the domain. -/
theorem app_const {n k s : Nat} {as : List Nat} {r : Nat} (hk : SP.sig.decls[k]? = some s)
    (hs : SP.sig.sorts[s]? = some (.fn as r)) {xs : List V} (hx : Forall2 (InDom SP) as xs) :
    (stage SP n).app ((stage SP n).const k) xs = gr SP n k xs := by
  have hf : SP.isFn (declSort SP k) = true := by rw [declSort_of hk, isFn_iff]; exact ⟨_, _, hs⟩
  rw [stage_const, if_pos hf, stage_app_fn]
  exact ((canon_same (SP := SP) (gr SP n) k).2 xs (by rw [fnArgs_of hk hs]; exact hx)).symm

omit hE in
/-- A constructor term is the constructor's code on its arguments. -/
theorem ctorVal_eq {n d cs C T Ss} (hd : (d, cs) ∈ SP.datatypes) (hc : (C, T, Ss) ∈ cs) {xs : List V}
    (hx : Forall2 (InDom SP) (SP.fnArgs C) xs) :
    ctorVal (SModel.low (stage SP n)) C xs = .obj (.ctor C xs) := by
  have hC : IsCtor SP C := ⟨d, cs, T, Ss, hd, hc⟩
  obtain ⟨sC, hsC, hlen, h0, h1⟩ := hD.ctor d cs C T Ss hd hc
  have hxl := ((forall2_iff _ _ _).mp hx).1
  unfold ctorVal SModel.low
  dsimp only
  by_cases hxe : xs = []
  · subst hxe
    have hSs : Ss = [] := List.eq_nil_of_length_eq_zero (by rw [← hlen, ← hxl]; rfl)
    have hnf : SP.isFn (declSort SP C) = false := by
      rw [declSort_of hsC, h0 hSs]
      cases e : SP.isFn d
      · rfl
      · obtain ⟨_, _, h⟩ := (isFn_iff d).mp e; rw [hF.dt d cs hd] at h; cases h
    simp only [List.isEmpty_nil, if_true]
    rw [stage_const, hnf, if_neg (by simp), gr_dt hD (Or.inl hC)]
    simp [baseApp, hC]
  · have hSs : Ss ≠ [] := by
      intro e; subst e; exact hxe (List.eq_nil_of_length_eq_zero (by rw [hxl, hlen]; rfl))
    rw [if_neg (by simpa using hxe), app_const hsC (h1 hSs) hx, gr_dt hD (Or.inl hC)]
    simp [baseApp, hC]

omit hE in
theorem dt_dom {n d cs} (hd : (d, cs) ∈ SP.datatypes) {v : V} : (stage SP n).dom d v ↔ InDom SP d v :=
  stage_dom (not_isFn (hF.dt d cs hd) (by simp))

/-- The term model satisfies the laws of the script. -/
theorem laws_model : SP.Laws (stage SP SP.defs.length) (fun v => sizeOf v) := by
  have hargs : ∀ {d cs C T Ss}, (d, cs) ∈ SP.datatypes → (C, T, Ss) ∈ cs → ∀ xs,
      Forall2 (stage SP SP.defs.length).dom (SP.argSorts C) xs → Forall2 (InDom SP) (SP.fnArgs C) xs := by
    intro d cs C T Ss hd hc xs h
    rw [argSorts_ctor hF hD hd hc] at h
    exact (stage_forall2 hF _ xs (fnArgs_nfn hF C)).mp h
  -- applying a tester or a selector to a value of its datatype
  have happ1 : ∀ {d cs C T Ss} (k : Nat), (d, cs) ∈ SP.datatypes → (C, T, Ss) ∈ cs →
      (k = T ∨ k ∈ Ss) → ∀ v, InDom SP d v →
      (stage SP SP.defs.length).app ((stage SP SP.defs.length).const k) [v] = baseApp SP k [v] := by
    intro d cs C T Ss k hd hc hk v hv
    rcases hk with rfl | hk
    · obtain ⟨sT, b, hT, hsT, _⟩ := hD.tester d cs C k Ss hd hc
      rw [app_const hT hsT (by exact ⟨hv, trivial⟩), gr_dt hD (Or.inr (Or.inl ⟨C, d, cs, Ss, hd, hc⟩))]
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem hk
      have hSi : Ss[i]? = some k := by rw [List.getElem?_eq_getElem hi, e]
      obtain ⟨sS, a, hS, hsS, _⟩ := hD.sel d cs C T Ss i k hd hc hSi
      rw [app_const hS hsS (by exact ⟨hv, trivial⟩),
        gr_dt hD (Or.inr (Or.inr ⟨C, i, d, cs, T, Ss, hd, hc, hSi⟩))]
  refine ⟨stage_sound hF hD hE _, defs_hold hF hD hE, ?sel, ?test, ?testOther, ?inj, ?distinct, ?expand,
    ?smaller, ?exhaust⟩
  case sel =>
    intro d cs C T Ss hd hc xs i S x hxs hS hx
    have hxs := hargs hd hc xs hxs
    rw [ctorVal_eq hF hD hd hc hxs, happ1 S hd hc (Or.inr (List.mem_of_getElem? hS)) _ (ctor_dom hF hD hd hc hxs),
      baseApp_sel hD ⟨d, cs, T, Ss, hd, hc, hS⟩, hx]
    rfl
  case test =>
    intro d cs C T Ss hd hc xs hxs
    have hxs := hargs hd hc xs hxs
    rw [ctorVal_eq hF hD hd hc hxs, happ1 T hd hc (Or.inl rfl) _ (ctor_dom hF hD hd hc hxs),
      baseApp_tester hD ⟨d, cs, Ss, hd, hc⟩]
    simp
  case testOther =>
    intro d cs C T Ss C' T' Ss' hd hc hc' hne ys hys
    have hys := hargs hd hc' ys hys
    rw [ctorVal_eq hF hD hd hc' hys, happ1 T hd hc (Or.inl rfl) _ (ctor_dom hF hD hd hc' hys),
      baseApp_tester hD ⟨d, cs, Ss, hd, hc⟩]
    simp [Ne.symm hne]
  case inj =>
    intro d cs C T Ss hd hc xs ys hxs hys he
    rw [ctorVal_eq hF hD hd hc (hargs hd hc xs hxs), ctorVal_eq hF hD hd hc (hargs hd hc ys hys)] at he
    simpa using he
  case distinct =>
    intro d cs C T Ss C' T' Ss' hd hc hc' hne xs ys hxs hys
    rw [ctorVal_eq hF hD hd hc (hargs hd hc xs hxs), ctorVal_eq hF hD hd hc' (hargs hd hc' ys hys)]
    simp [hne]
  case expand =>
    intro d cs C T Ss hd hc v hv ht
    have hv := (dt_dom hF hD hd).mp hv
    obtain ⟨C', T', Ss', ys, hc', rfl, hys⟩ := dom_ctor hF hD hd hv
    rw [happ1 T hd hc (Or.inl rfl) _ hv, baseApp_tester hD ⟨d, cs, Ss, hd, hc⟩] at ht
    simp only [Val.bool.injEq, decide_eq_true_eq] at ht
    subst ht
    have hmap : Ss.map (fun S => (stage SP SP.defs.length).app ((stage SP SP.defs.length).const S)
        [.obj (.ctor C' ys)]) = ys := by
      obtain ⟨_, _, hlen, _, _⟩ := hD.ctor d cs C' T Ss hd hc
      have hyl := ((forall2_iff _ _ _).mp hys).1
      apply List.ext_getElem (by rw [List.length_map, hyl, hlen])
      intro i h1 h2
      rw [List.getElem_map]
      have hSi : Ss[i]? = some Ss[i] := List.getElem?_eq_getElem _
      rw [happ1 Ss[i] hd hc (Or.inr (List.getElem_mem _)) _ hv,
        baseApp_sel hD ⟨d, cs, T, Ss, hd, hc, hSi⟩, List.getElem?_eq_getElem h2]
      rfl
    rw [hmap, ctorVal_eq hF hD hd hc hys]
  case smaller =>
    intro d cs C T Ss hd hc xs x hxs hx
    rw [ctorVal_eq hF hD hd hc (hargs hd hc xs hxs)]
    have := List.sizeOf_lt_of_mem hx
    simp only [Val.obj.sizeOf_spec, Code.ctor.sizeOf_spec]
    omega
  case exhaust =>
    intro d cs hd v hv
    have hv := (dt_dom hF hD hd).mp hv
    obtain ⟨C', T', Ss', ys, hc', rfl, hys⟩ := dom_ctor hF hD hd hv
    refine ⟨(C', T', Ss'), hc', ?_⟩
    rw [happ1 T' hd hc' (Or.inl rfl) _ hv, baseApp_tester hD ⟨d, cs, Ss', hd, hc'⟩]
    simp

end TermModel

/-! ## The facts from the checks -/

namespace TermModel

variable {SP : SProblem}

theorem nodupB_iff : ∀ l : List Nat, nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | x :: xs => by simp [nodupB, nodupB_iff xs, List.nodup_cons]

theorem flatMap_unique {α : Type} {f : α → List Nat} : ∀ {l : List α}, (l.flatMap f).Nodup →
    ∀ {x y : α} {k : Nat}, x ∈ l → y ∈ l → k ∈ f x → k ∈ f y → x = y
  | [], _, _, _, _, hx, _, _, _ => by simp at hx
  | a :: l, h, x, y, k, hx, hy, kx, ky => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, hl, hdis⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact absurd rfl (hdis k kx k (List.mem_flatMap.mpr ⟨y, hy', ky⟩))
    · exact absurd rfl (hdis k ky k (List.mem_flatMap.mpr ⟨x, hx', kx⟩))
    · exact flatMap_unique hl hx' hy' kx ky

theorem flatMap_nodup_of_mem {α : Type} {f : α → List Nat} : ∀ {l : List α} {x : α}, (l.flatMap f).Nodup →
    x ∈ l → (f x).Nodup
  | [], _, _, hx => by simp at hx
  | a :: l, x, h, hx => by
    rw [List.flatMap_cons, List.nodup_append] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact flatMap_nodup_of_mem h.2.1 hx

theorem nodup_getElem?_inj : ∀ {l : List Nat} {i j k : Nat}, l.Nodup → l[i]? = some k → l[j]? = some k → i = j
  | [], _, _, _, _, hi, _ => by simp at hi
  | a :: l, i, j, k, h, hi, hj => by
    rw [List.nodup_cons] at h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hi; exact absurd (List.mem_of_getElem? hj) h.1
    | succ i =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hj
        subst hj; exact absurd (List.mem_of_getElem? hi) h.1
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi hj
        rw [nodup_getElem?_inj h.2 hi hj]

theorem lookup_of_mem {l : List (Nat × List (Nat × Nat × List Nat))} (h : nodupB (l.map (·.1)) = true)
    {d : Nat} {cs : List (Nat × Nat × List Nat)} (hd : (d, cs) ∈ l) : l.lookup d = some cs := by
  have : ∀ (l : List (Nat × List (Nat × Nat × List Nat))), (d, cs) ∈ l →
      ∃ cs', l.lookup d = some cs' ∧ (d, cs') ∈ l := by
    intro l hd
    induction l with
    | nil => simp at hd
    | cons e l ih =>
      obtain ⟨e1, e2⟩ := e
      by_cases he : d = e1
      · subst he; exact ⟨e2, by simp, List.mem_cons_self⟩
      · have hb : (d == e1) = false := by simpa using he
        rcases List.mem_cons.mp hd with e | hd
        · simp only [Prod.mk.injEq] at e; exact absurd e.1 he
        · obtain ⟨cs', h1, h2⟩ := ih hd
          exact ⟨cs', by simp [List.lookup_cons, hb, h1], List.mem_cons_of_mem _ h2⟩
  obtain ⟨cs', h1, h2⟩ := this l hd
  rw [h1, nodupB_unique h h2 hd]

/-- The datatype facts, from `SProblem.dtSymsOk` and `defsOk`. -/
theorem dtFacts (hS : SortsSpec SP) : DtFacts SP := by
  have hm := hS.model
  simp only [SProblem.modelOk, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨_, _⟩, hdt⟩, hdefs⟩ := hm
  have hdt' := hdt
  simp only [SProblem.dtSymsOk, Bool.and_eq_true, List.all_eq_true] at hdt'
  obtain ⟨⟨hsorts, hsyms⟩, hall⟩ := hdt'
  rw [nodupB_iff] at hsyms
  let g := fun c : Nat × Nat × List Nat => c.1 :: c.2.1 :: c.2.2
  have uniq : ∀ {d cs c d' cs' c' k}, (d, cs) ∈ SP.datatypes → c ∈ cs → k ∈ g c →
      (d', cs') ∈ SP.datatypes → c' ∈ cs' → k ∈ g c' → d = d' ∧ cs = cs' ∧ c = c' := by
    intro d cs c d' cs' c' k hd hc hk hd' hc' hk'
    have e := flatMap_unique (f := fun dc : Nat × List (Nat × Nat × List Nat) => dc.2.flatMap g) hsyms hd hd'
      (List.mem_flatMap.mpr ⟨c, hc, hk⟩) (List.mem_flatMap.mpr ⟨c', hc', hk'⟩)
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨rfl, rfl, flatMap_unique (flatMap_nodup_of_mem (f := fun dc : Nat × List (Nat × Nat × List Nat) =>
      dc.2.flatMap g) hsyms hd) hc hc' hk hk'⟩
  have tri : ∀ {d cs C T Ss}, (d, cs) ∈ SP.datatypes → (C, T, Ss) ∈ cs → C ∉ T :: Ss ∧ T ∉ Ss ∧ Ss.Nodup := by
    intro d cs C T Ss hd hc
    have := flatMap_nodup_of_mem (f := g) (flatMap_nodup_of_mem (f := fun dc : Nat × List (Nat × Nat × List Nat) =>
      dc.2.flatMap g) hsyms hd) hc
    simp only [g, List.nodup_cons] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have mem_g : ∀ {C T : Nat} {Ss : List Nat}, C ∈ g (C, T, Ss) ∧ T ∈ g (C, T, Ss) ∧ ∀ S ∈ Ss, S ∈ g (C, T, Ss) :=
    fun {C T Ss} => ⟨by simp [g], by simp [g], fun S h => by simp [g, h]⟩
  have hdtSym : ∀ k, (IsCtor SP k ∨ (∃ C, TesterOf SP k C) ∨ ∃ C i, SelOf SP k C i) → k ∈ SP.dtSyms := by
    intro k hk
    unfold SProblem.dtSyms
    rcases hk with ⟨d, cs, T, Ss, hd, hc⟩ | ⟨C, d, cs, Ss, hd, hc⟩ | ⟨C, i, d, cs, T, Ss, hd, hc, hi⟩
    · exact List.mem_flatMap.mpr ⟨_, hd, List.mem_flatMap.mpr ⟨_, hc, mem_g.1⟩⟩
    · exact List.mem_flatMap.mpr ⟨_, hd, List.mem_flatMap.mpr ⟨_, hc, mem_g.2.1⟩⟩
    · exact List.mem_flatMap.mpr ⟨_, hd, List.mem_flatMap.mpr ⟨_, hc, mem_g.2.2 _ (List.mem_of_getElem? hi)⟩⟩
  refine ⟨?lookup, ?ctor, ?tester, ?sel, ?ctorUniq, ?testerUniq, ?selUniq, ?ctorNotTester, ?ctorNotSel,
    ?testerNotSel, ?notDef⟩
  case lookup => intro d cs hd; exact lookup_of_mem hsorts hd
  case ctor =>
    intro d cs C T Ss hd hc
    have h := (hall (d, cs) hd (C, T, Ss) hc)
    obtain ⟨⟨hC, _⟩, _⟩ := h
    split at hC
    · rename_i s hs
      refine ⟨s, hs, ?_⟩
      by_cases hSs : Ss = []
      · subst hSs
        have hsd : s = d := by simpa using hC
        have hu := (hS.dt d cs hd).2.1
        refine ⟨?_, fun _ => hsd, fun h => absurd rfl h⟩
        simp [SProblem.fnArgs, hs, hsd, hu]
      · rw [if_neg (by simpa using hSs)] at hC
        split at hC
        · rename_i as r hsr
          simp only [Bool.and_eq_true, beq_iff_eq] at hC
          obtain ⟨rfl, hl⟩ := hC
          have hf : SP.fnArgs C = as := by simp [SProblem.fnArgs, hs, hsr]
          exact ⟨by rw [hf]; exact hl, fun h => absurd h hSs, fun _ => by rw [hf]; exact hsr⟩
        · cases hC
    · cases hC
  case tester =>
    intro d cs C T Ss hd hc
    have h := (hall (d, cs) hd (C, T, Ss) hc)
    obtain ⟨⟨_, hT⟩, _⟩ := h
    split at hT
    · rename_i s hs
      split at hT
      · rename_i d' b hsb
        simp only [Bool.and_eq_true, beq_iff_eq, SSig.is] at hT
        obtain ⟨rfl, hb⟩ := hT
        exact ⟨s, b, hs, hsb, hb⟩
      · cases hT
    · cases hT
  case sel =>
    intro d cs C T Ss i S hd hc hi
    have h := (hall (d, cs) hd (C, T, Ss) hc)
    simp only [List.mem_range] at h
    have hlt : i < Ss.length := by
      rcases Nat.lt_or_ge i Ss.length with h' | h'
      · exact h'
      · rw [List.getElem?_eq_none h'] at hi; cases hi
    have h := h.2 i hlt
    rw [hi] at h
    simp only at h
    split at h
    · rename_i s hs
      split at h
      · rename_i d' a hsa
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, ha⟩ := h
        exact ⟨s, a, hs, hsa, ha⟩
      · cases h
    · cases h
  case ctorUniq =>
    intro d cs C T Ss d' cs' T' Ss' hd hc hd' hc'
    obtain ⟨e1, _, e3⟩ := uniq hd hc mem_g.1 hd' hc' mem_g.1
    simp only [Prod.mk.injEq] at e3
    exact ⟨e1, e3.2.1, e3.2.2⟩
  case testerUniq =>
    rintro k C C' ⟨d, cs, Ss, hd, hc⟩ ⟨d', cs', Ss', hd', hc'⟩
    obtain ⟨_, _, e3⟩ := uniq hd hc mem_g.2.1 hd' hc' mem_g.2.1
    simp only [Prod.mk.injEq] at e3
    exact e3.1
  case selUniq =>
    rintro k C i C' i' ⟨d, cs, T, Ss, hd, hc, hi⟩ ⟨d', cs', T', Ss', hd', hc', hi'⟩
    obtain ⟨_, _, e3⟩ := uniq hd hc (mem_g.2.2 _ (List.mem_of_getElem? hi)) hd' hc'
      (mem_g.2.2 _ (List.mem_of_getElem? hi'))
    simp only [Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl, rfl⟩ := e3
    exact ⟨rfl, nodup_getElem?_inj (tri hd hc).2.2 hi hi'⟩
  case ctorNotTester =>
    rintro k C ⟨d, cs, T, Ss, hd, hc⟩ ⟨d', cs', Ss', hd', hc'⟩
    obtain ⟨_, _, e3⟩ := uniq hd hc mem_g.1 hd' hc' mem_g.2.1
    simp only [Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl, rfl⟩ := e3
    exact (tri hd hc).1 List.mem_cons_self
  case ctorNotSel =>
    rintro k C i ⟨d, cs, T, Ss, hd, hc⟩ ⟨d', cs', T', Ss', hd', hc', hi⟩
    obtain ⟨_, _, e3⟩ := uniq hd hc mem_g.1 hd' hc' (mem_g.2.2 _ (List.mem_of_getElem? hi))
    simp only [Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl, rfl⟩ := e3
    exact (tri hd hc).1 (List.mem_cons_of_mem _ (List.mem_of_getElem? hi))
  case testerNotSel =>
    rintro k C C' i ⟨d, cs, Ss, hd, hc⟩ ⟨d', cs', T', Ss', hd', hc', hi⟩
    obtain ⟨_, _, e3⟩ := uniq hd hc mem_g.2.1 hd' hc' (mem_g.2.2 _ (List.mem_of_getElem? hi))
    simp only [Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl, rfl⟩ := e3
    exact (tri hd hc).2.1 (List.mem_of_getElem? hi)
  case notDef =>
    intro k hk
    cases hi : defIdx SP k with
    | none => rfl
    | some j =>
      exfalso
      obtain ⟨hj, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      simp only [SProblem.defsOk, Bool.and_eq_true, List.all_eq_true] at hdefs
      have := hdefs.1.2 _ (List.getElem_mem hj)
      simp only [beq_iff_eq] at hp
      rw [hp] at this
      simp only [Bool.not_eq_true'] at this
      exact absurd (hdtSym k hk) (by simpa using this)

theorem not_isFn_of {a : Nat} (h : SP.isFn a = false) : ¬ IsFn SP a := fun h' => by
  rw [(isFn_iff a).mpr h'] at h; cases h

/-- The sort facts, from `SProblem.sortsOk`, `fnSortsOk` and `inhabitedOk`. -/
theorem sortFacts (hS : SortsSpec SP) : SortFacts SP := by
  have hm := hS.model
  simp only [SProblem.modelOk, Bool.and_eq_true] at hm
  obtain ⟨⟨⟨hinh, hfs⟩, _⟩, _⟩ := hm
  simp only [SProblem.fnSortsOk, List.all_eq_true] at hfs
  have hfn : ∀ (s : Nat) (as : List Nat) (r : Nat), SP.sig.sorts[s]? = some (SSort.fn as r) →
      (∀ a ∈ as, ¬ IsFn SP a) ∧ ¬ IsFn SP r := by
    intro s as r hs
    have := hfs _ (List.mem_of_getElem? hs)
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at this
    exact ⟨fun a ha => not_isFn_of (this.1 a ha), not_isFn_of this.2⟩
  have har : ∀ (s i e : Nat), SP.sig.sorts[s]? = some (SSort.array i e) → ¬ IsFn SP i ∧ ¬ IsFn SP e := by
    intro s i e hs
    have := hfs _ (List.mem_of_getElem? hs)
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
    exact ⟨not_isFn_of this.1, not_isFn_of this.2⟩
  have hargs : ∀ C, ∀ a ∈ SP.fnArgs C, ∃ (s r : Nat), SP.sig.sorts[s]? = some (SSort.fn (SP.fnArgs C) r) := by
    intro C a ha
    unfold SProblem.fnArgs at ha ⊢
    cases hC : SP.sig.decls[C]? with
    | none => simp [hC] at ha
    | some s =>
      cases hs : SP.sig.sorts[s]? with
      | none => simp [hC, hs] at ha
      | some so => cases so <;> simp [hC, hs] at ha ⊢ <;> exact ⟨s, _, hs⟩
  have hcf : ∀ C, ∀ a ∈ SP.fnArgs C, ¬ IsFn SP a := by
    intro C a ha
    obtain ⟨s, r, hs⟩ := hargs C a ha
    exact (hfn s _ r hs).1 a ha
  have hfa : ∀ C, ∀ a ∈ SP.fnArgs C, a < SP.sig.sorts.length := by
    intro C a ha
    obtain ⟨s, r, hs⟩ := hargs C a ha
    exact (hS.fn s _ r hs).1 a ha
  refine ⟨fun s as r hs => ⟨fun a ha => ⟨(hS.fn s as r hs).1 a ha, (hfn s as r hs).1 a ha⟩,
      (hS.fn s as r hs).2, (hfn s as r hs).2⟩,
    fun s i e hs => ⟨(hS.array s i e hs).1, (har s i e hs).1, (hS.array s i e hs).2, (har s i e hs).2⟩,
    hS.decls, fun d cs hd => (hS.dt d cs hd).2.1, ?_⟩
  intro s hs hn
  have hr := inhabited_rounds SP hfa (fun s as r h => (hS.fn s as r h).2) (fun s i e h => (hS.array s i e h).2)
    SP.sig.sorts.length s hs
  simp only [SProblem.inhabitedOk, List.all_eq_true, List.mem_range] at hinh
  have := hinh s hs
  unfold SProblem.inhabited at this
  rw [hr] at this
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp this
  unfold dflt; rw [hv]
  exact dfltR_dom SP hcf _ s v hn hv

/-- The definition facts, from `SProblem.defsOk`. -/
theorem defFacts (hS : SortsSpec SP) : DefFacts SP := by
  have hm := hS.model
  simp only [SProblem.modelOk, Bool.and_eq_true] at hm
  obtain ⟨_, hdefs⟩ := hm
  simp only [SProblem.defsOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hdefs
  obtain ⟨⟨hnd, _⟩, hok⟩ := hdefs
  rw [nodupB_iff] at hnd
  have hlt : ∀ {j : Nat} {d : SDef}, SP.defs[j]? = some d → j < SP.defs.length := by
    intro j d hd
    rcases Nat.lt_or_ge j SP.defs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hd; cases hd
  have hidx : ∀ j d, SP.defs[j]? = some d → defIdx SP d.sym = some j := by
    intro j d hd
    have hj := hlt hd
    have hdj : SP.defs[j] = d := by rw [List.getElem?_eq_getElem hj] at hd; exact Option.some.inj hd
    unfold defIdx
    rw [List.findIdx?_eq_some_iff_getElem]
    refine ⟨hj, by simp [hdj], ?_⟩
    intro j' hj' e
    simp only [beq_iff_eq] at e
    have := nodup_getElem?_inj hnd (i := j') (j := j) (k := d.sym)
      (by rw [List.getElem?_map, List.getElem?_eq_getElem (Nat.lt_trans hj' hj)]; simp [e])
      (by rw [List.getElem?_map, hd]; rfl)
    omega
  refine ⟨fun j d hd => ?_, ?_⟩
  · have h := hok j (hlt hd)
    rw [hd] at h
    simp only [SProblem.defOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hw, ht⟩, hr⟩, hnf⟩, hdecl⟩, hps⟩, hnodes⟩, hcs⟩ := h
    refine ⟨hidx j d hd, hw, ht, by simpa using hr, not_isFn_of (by simpa using hnf), ?_, ?_, ?_, ?_⟩
    · split at hdecl
      · rename_i s hs
        refine ⟨s, hs, fun hp => ?_, fun hp => ?_⟩
        · rwa [if_pos (by simp [hp])] at hdecl
        · rw [if_neg (by simpa using hp)] at hdecl
          split at hdecl
          · rename_i as r hsr
            simp only [Bool.and_eq_true, beq_iff_eq] at hdecl
            obtain ⟨rfl, hres⟩ := hdecl
            exact ⟨r, hsr, hres⟩
          · cases hdecl
      · cases hdecl
    · simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hps
      exact fun p hp => ⟨(hps p hp).1, not_isFn_of (by simpa using (hps p hp).2)⟩
    · intro b n hb hfn
      simp only [List.all_eq_true, List.mem_range] at hnodes
      have hbl : b < d.nodes.length := by
        rcases Nat.lt_or_ge b d.nodes.length with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none h'] at hb; cases hb
      have := hnodes b hbl
      rw [hb] at this
      cases n <;> first
        | exact ⟨_, rfl⟩
        | exact absurd hfn (not_isFn_of (by simpa using this))
    · intro b k hb
      simp only [List.all_eq_true] at hcs
      have hk : k ∈ d.consts := List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hb, rfl⟩
      have hno := hcs k hk
      unfold depth
      cases hi : defIdx SP k with
      | none => simp
      | some i =>
        obtain ⟨hi', hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
        simp only [Option.map_some, Option.getD_some]
        by_cases hij : i < j
        · omega
        · exfalso
          have hmem : SP.defs[i] ∈ SP.defs.drop j :=
            List.mem_drop_iff_getElem.mpr ⟨i - j, by omega, by congr 1; omega⟩
          simp only [Bool.not_eq_true', List.any_eq_false] at hno
          exact hno _ hmem hp
  · intro k j hi
    obtain ⟨hj, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
    exact ⟨SP.defs[j], List.getElem?_eq_getElem hj, by simpa using hp⟩

end TermModel

open TermModel in
/-- Every script that passes the checks has a model of its laws, over the
    rationals: the term model. -/
theorem SProblem.laws_model {SP : SProblem} (hS : SortsSpec SP) :
    SP.Laws (stage SP SP.defs.length) (fun v => sizeOf v) :=
  TermModel.laws_model (sortFacts hS) (dtFacts hS) (defFacts hS)

attribute [local instance low] Lean.Grind.Ring.intCast in
/-- The rationals have floors. -/
theorem rat_floor (r : Rat) : ∃ k : Int, IsFloor r k :=
  ⟨r.floor, Rat.floor_le r, by have := Rat.lt_floor_add_one r; simpa using this⟩

/-- `Trace.unsat` does not hold vacuously: a script whose unsat answer checks
    has a model of its laws, over the rationals, where its assertions do not
    all hold. -/
theorem Trace.unsat_model {SP : SProblem} {P : Problem} {tr : Trace} {A : Answer}
    (hc : tr.check SP P A = true) (hA : P.accepts A = true) :
    ∃ (M : Surf.Model Rat Code) (size : Val Rat Code → Nat), SP.Laws M size ∧
      ¬ ∀ a ∈ SP.asserts, Surf.holds M.toInterp SP.nodes a :=
  ⟨_, _, SProblem.laws_model (check_spec hc).sorts,
    fun h => Trace.unsat hc hA _ _ (SProblem.laws_model (check_spec hc).sorts) rat_floor h⟩


end Vik.Lower
