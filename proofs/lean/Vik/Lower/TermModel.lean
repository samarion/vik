import Vik.Lower.Model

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
theorem dfltR_dom (hcf : ∀ C, ∀ a ∈ SP.fnArgs C, ¬ IsFn SP a)
    :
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

end TermModel

end Vik.Lower
