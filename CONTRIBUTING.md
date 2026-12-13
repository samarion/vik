# Contributing to VIK

## Guidelines

- KISS: Keep It Short and Simple.
- No hard wraps in Markdown and LaTeX: one paragraph per line, which keeps the diffs readable.
- Commit messages start with an imperative verb. Short and clear. First line less than 60 chars. Markdown welcome. Example: prefer ``Move `Simplifier` to `vik` `` to `The simplifier joins the solver`. See [How to write a git commit message](https://cbea.ms/git-commit/).
- Format the sources and the build before pushing: `sbt formatAll`. CI checks `formatCheckAll`. Both cover the projects outside the root aggregate (`bench`, `smtlibutils`, the playgrounds, `graal`), which `scalafmtAll` alone skips.
- Every fixed bug gets a witness: a corpus file under `corpus/<logic>/vik/` or a unit test, and `Fixes #N` in the commit. `CorpusTest` checks every model of the corpus against its script's assertions (`Session`'s `checkModels`, `(set-option :check-models true)`), and a file whose model fails today has a `model:` line in `corpus/ignore.txt` naming its issue. `smtlibutils/runMain ch.epfl.lara.vik.smtlib.ignorestamp` updates that list after a change: it removes the lines of the files that pass now and adds the ones that fail. `bench/runMain ch.epfl.lara.vik.bench.evaluation.SolverCheck` and `ModelCheck` check answers and models against other solvers; run `smtlibutils/runMain ch.epfl.lara.vik.smtlib.expectstamp` after a change to outputs, and review its diff.

## Components

| Package | Description |
|---|---|
| [`egraph`](egraph/src/main/scala/ch/epfl/lara/vik/egraph) | Congruence closure with disequalities, backtracking and explanations. |
| [`cdclt`](cdclt/src/main/scala/ch/epfl/lara/vik/cdclt) | A CDCL(T) SAT solver parameterized by theory solvers. |
| [`lia`](lia/src/main/scala/ch/epfl/lara/vik/lia) | Linear arithmetic by simplex, with bound propagation and branch and bound. |
| [`smtlib`](smtlib/src/main/scala/ch/epfl/lara/vik/smtlib) | SMT-LIB 2 parser and printer. |
| [`vik`](vik/src/main/scala/ch/epfl/lara/vik) | The SMT solver: terms, lowering, simplification, the theory combination, and the session that runs scripts. |
| [`playground`](playground/src/main/scala/ch/epfl/lara/vik/playground) | Browser playgrounds for the e-graph and for SMT-LIB scripts. |
| [`docsPlayground`](docsPlayground/src/main/scala/ch/epfl/lara/vik/docs) | The solver as a WebAssembly module for the documentation site's runnable snippets. |
| [`bench`](bench/src/main/scala/ch/epfl/lara/vik/bench) | JMH benchmarks of every module and the comparison with other solvers. |

## Requirements

- A JDK (17 or later)
- [sbt](https://www.scala-sbt.org/) 2
- [Node.js](https://nodejs.org/) 24 or later, for the Scala.js tests (WebAssembly) and the playground
- [LLVM](https://llvm.org/) with clang, for Scala Native: on the path, or `LLVM_BIN` set to its `bin` directory before starting sbt (an LLVM release unpacked in a user directory works; its clang may need `libtinfo5`, which the Ubuntu archive's package provides in user space with `LD_LIBRARY_PATH`)

## Development

Subprojects: `egraph`, `cdclt`, `lia`, `vik` and `smtlib` on the JVM, the same with a `JS` suffix on Scala.js (same sources, linked to WebAssembly: Scala.js's WebAssembly backend, run by Node.js 24 or later) and with a `Native` suffix on Scala Native (same sources, compiled with clang), `smtlibutils` (the corpus, its importer and its tests, on the JVM), `playground` (the browser playgrounds, WebAssembly too), `docsPlayground` (the solver for the site's snippets), `graal` (the GraalVM native images, below) and `bench` (the benchmarks, below).

```sh
sbt compile     # the five modules on the JVM
sbt test        # their tests
sbt testJVM     # the same, with the corpus tests of smtlibutils
sbt testJS      # the five modules on Scala.js (WebAssembly)
sbt testNative  # and on Scala Native
```

`sbt "vik/run problem.smt2"` runs the command line of the checkout on an SMT-LIB script.

The solver also builds as a GraalVM native image (`graal`, sbt-native-image), and every suite the JVM runs builds into an image of its own and runs there, the corpus among them — what the binary answers, not only that it starts. The list of suites is generated from what sbt discovers, so it cannot fall behind:

```sh
bench/graal.sh                                        # target/graal/vik, the solver as a native binary
sbt "graal/nativeImageTest; graal/nativeImageTestRun"  # every suite as a native image, run
```

The SMT-LIB files used by the tests and the benchmarks are the corpus in [corpus/](corpus/README.md), by logic and origin (SMT-LIB releases, the 2026 submission repository, and the regression suites of cvc5, z3 and princess, with their licenses). The JVM test `CorpusTest` registers one test per file: the answers must be the file's statuses within a fuel (work counted, not timed, so the same on every machine), and the model of every `sat` must make the file's assertions true (the session's model-check mode); `corpus/ignore.txt` names the files known to fail, with the reason, and the test asks for a line to be removed when its file passes.

### Benchmarks

[JMH](https://github.com/openjdk/jmh) benchmarks for every module live in the `bench` subproject, with the workloads and results kept per module:

```sh
sbt "bench/Jmh/run -l"                # lists the benchmarks
sbt "bench/Jmh/run .*EGraphBench.*"   # the benchmarks matching a regex
```

See [bench/README.md](bench/README.md) for running and result files, and [bench/results/egraph](bench/results/egraph/README.md), [cdclt](bench/results/cdclt/README.md), [lia](bench/results/lia/README.md), [sexpr](bench/results/sexpr/README.md), [smtlib](bench/results/smtlib/README.md) and [smt](bench/results/smt/README.md) (SMT-LIB instances and the comparison with z3, cvc5, princess and SMTInterpol, in process through their Java bindings and as separate processes) for the workloads and current results.

### Documentation

`sbt site` generates the documentation site in `target/unidoc`: the guide of [docs/_docs](docs/_docs) and the API documentation of the six modules, as one Scaladoc site. The guide's SMT-LIB snippets run in the reader's browser: the `docsPlayground` module is linked to WebAssembly (1.2 MB) into `docs/_assets/js/vik/`, and [docs/_assets/js/snippets.js](docs/_assets/js/snippets.js) gives every `smt2` block a Run button (the snippets are editable). Serve the output directory to read it — the WebAssembly module is fetched, so `file://` will not do:

```sh
sbt site
python3 -m http.server --directory target/unidoc 8000
```

CI builds the site on every push and keeps it as the `docs` artifact. On `main`, the `pages` job publishes it at https://epfl-lara.github.io/vik/ through GitHub Pages, whose source in the repository's settings is "GitHub Actions".

### Playgrounds

Build them, serve the output directory, and open <http://localhost:8000/classes/index.html>: an e-graph playground (equalities in, the e-graph drawn) and an SMT-LIB playground (a script in, the answers and the lowered script out). The pages load the solver as a WebAssembly module (Scala.js's WebAssembly backend), which needs a current browser — Wasm GC and the `exnref` exception handling — and a server: the module fetches `main.wasm`.

```sh
sbt "playground/copyResources; playground/fastLinkJS"
python3 -m http.server --directory target/out/sjs1/scala-3.10.1/playground 8000
```

## Fuzzing

[`bench/fuzz.py`](bench/fuzz.py) compares VIK with z3 and cvc5 on random scripts: datatypes, bit-vectors, integers, functions and arrays, push and pop. A finding is a check-sat that VIK answers against both of them, a model that z3 finds contradicts its script, or a crash. Nothing runs it automatically: run it by hand, for instance after a change to datatypes, bit-vectors, arrays or models. It exits with 1 on a finding that is not the shape of a known open issue (`KNOWN` in the script); its report lists the findings, and `target/fuzz/failures/` holds their scripts, each with a minimized copy.

It needs Python 3 alone, z3 and cvc5 (those of `bench/fetch-native.sh`, or else the ones on the `PATH`), and the classpath of the bench project, which it asks sbt for (`--classpath` skips that):

```sh
bench/fuzz.py run --minutes 5                       # today's seed; the report in target/fuzz/report.md
bench/fuzz.py run --seed 20261118 --minutes 20      # the scripts of that seed again
bench/fuzz.py show 20261118 4316                    # one script of that run, by its index
bench/fuzz.py check target/fuzz/failures/*.smt2     # the comparison again, on given scripts
```

A run prints its seed and commit. A script depends on the seed, its index and `bench/fuzz.py` alone, so on that commit `bench/fuzz.py show <seed> <index> > s.smt2` writes it again, and `bench/fuzz.py check s.smt2` runs the comparison on it. `--lift 125` generates and reports the shape of a known issue again, to check its fix. Once the fix is merged, delete the issue's line from `KNOWN` and the code that reads it.

## Releasing

A release is made by the [Release](.github/workflows/release.yml) workflow, run by hand on a commit whose CI passed: `gh workflow run release.yml -f version=v0.1.0`, or from the Actions tab. It signs and publishes the five library modules (JVM, Scala.js and Scala Native rows) to Maven Central under `ch.epfl.lara`, with the version `0.1.0` (sbt-dynver reads it from the tag `v0.1.0`, which the workflow creates first in its checkout; the version between tags is a snapshot and is never published). Then it pushes the tag and creates the GitHub release, with notes generated from the merged pull requests, so a GitHub release is always on Maven Central too. A failed run can be run again: what the previous one did is kept. After a release, update the version in the commands of [docs/_docs/index.md](docs/_docs/index.md) and of the pages of [docs/_docs/components/](docs/_docs/components/), and the Scala version of the `scala run -S` if the build moved to a newer one.

The artifacts are `vik`, `vik-certificates`, `vik-smtlib`, `vik-egraph`, `vik-cdclt` and `vik-lia`, and their packages are `ch.epfl.lara.vik` and its subpackages. The API documentation is in the javadoc jars of the JVM rows only. The Scala.js and Scala Native rows have the same sources, and their javadoc jars are empty.

The workflow needs four secrets in the repository's `release` environment (Settings → Environments), the same as ScalaZ3's: `SONATYPE_USERNAME` and `SONATYPE_PASSWORD`, the two halves of a Central Portal user token for an account that can publish to `ch.epfl.lara`, and `PGP_SECRET` and `PGP_PASSPHRASE`, the signing key (`gpg --armor --export-secret-keys <fingerprint>`, or its base64 encoding) and its passphrase. Set each with `gh secret set <name> --env release`.
