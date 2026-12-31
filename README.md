# Gaussian waves on graphs of finite cone type

Lean 4 proofs accompanying *The Gaussian Wave for Graphs of Finite Cone Type* by Amir Dembo and Theo McKenzie.

To read the main results, start with [Theorem 1.9](GaussianWave/MainResults.lean) and [the statements in paper order](GaussianWave/Paper.lean). The [theorem guide](THEOREMS.md) links the numbered results to definitions and proofs, including the hypotheses on energies, scale and entropy. The guide also lists proof differences, external results and the open question.

At every regular energy, a centered, type-invariant typical solution with finite second moments is Gaussian. Identifying it as a multiple of the specified wave uses an additional exclusion. The finite-graph comparison permits a separate scale for each eigenvector. Proposition 1.16 gives scale one for Gaussian superpositions. Question 1.15 about individual eigenvectors remains open.

## First run

Install Git, [Lean using Elan](https://lean-lang.org/install/) and Python 3.9 or newer. The [command-line instructions](https://lean-lang.org/install/manual/) are an alternative to the Lean setup in VS Code. Reopen the terminal after installation. Elan selects the pinned Lean version when you enter the project. The first run needs internet access and several GB of disk space.

For a downloaded source archive named `GaussianWave.zip`, save it in Downloads. Use an empty destination. For a Git checkout, open the folder containing `lakefile.toml` and start at the version checks.

### macOS · Terminal

```sh
cd "$HOME/Downloads"
unzip GaussianWave.zip -d gw-check
cd gw-check/GaussianWave
git --version
elan --version
python3 --version
python3 scripts/verify.py --cache --manifest
```

### Linux · Terminal

```sh
cd "$HOME/Downloads"
unzip GaussianWave.zip -d gw-check
cd gw-check/GaussianWave
git --version
elan --version
python3 --version
python3 scripts/verify.py --cache --manifest
```

### Windows · PowerShell

Use a short path to leave room for dependency filenames. If Python is installed as `python`, replace `py -3` with `python` in both commands.

```powershell
Set-Location "$HOME\Downloads"
Expand-Archive -LiteralPath .\GaussianWave.zip -DestinationPath "$HOME\gw"
Set-Location "$HOME\gw\GaussianWave"
git --version
elan --version
py -3 --version
py -3 scripts\verify.py --cache --manifest
```

The script stops on a failed check. Success ends with `Build, statement checks, axiom audit, dependency checks and kernel replay passed.` On subsequent runs omit `--cache`. After editing a file, also omit `--manifest`, which compares the distributed sources with `SHA256SUMS`. If your computer runs low on memory, set `export LEAN_NUM_THREADS=1` in Terminal or `$env:LEAN_NUM_THREADS = "1"` in PowerShell before starting again. The default in the script is two threads.

## Check individual steps

With Elan and Git installed you can run these commands individually on all three systems. Stop at the first error. The optional [mathlib cache](https://leanprover-community.github.io/install/project.html) command here downloads the full cache. The Python script requests only the imports used by this project.

```text
lean --version
lake exe cache get
lake build
lake env lean checks/Statements.lean
lake env lean checks/Audit.lean
lake env lean checks/ProofDependencies.lean
lake env lean --run checks/KernelReplay.lean
```

* [Statements](checks/Statements.lean) uses the public import to check the main conclusions against explicit types. It prints the signatures of Theorems 1.9 and 1.14.
* [Audit](checks/Audit.lean) collects transitive axioms of the logical declarations of every imported project module, including private lemmas. Only `propext`, `Classical.choice` and `Quot.sound` are allowed.
* [ProofDependencies](checks/ProofDependencies.lean) checks required and forbidden dependencies in selected statement and proof terms. For example, the proof of Gaussianity at every regular energy avoids the Section 6 exception set.
* [KernelReplay](checks/KernelReplay.lean) starts from the external imports and resubmits the project’s logical constants to the Lean kernel. It rejects project axioms, unexpected unsafe declarations and inconsistent duplicates. Compiler-generated `_unsafe_rec` implementations are counted and skipped. Mathlib is an imported dependency. Replay uses the same Lean kernel and repeats the axiom audit.

Lean checks formal statements. Assessing their correspondence to the paper requires reading the mathematical definitions and quantifiers.

## Use the proofs

Open this entire directory in VS Code with the Lean 4 extension. After the build, create a Lean file here with the following contents to inspect the public API.

```lean
import GaussianWave

#check GaussianWave.theorem_1_9
#check GaussianWave.Paper.theorem_1_13
#check GaussianWave.Paper.theorem_1_14
#check GaussianWave.Paper.proposition_1_16
#print GaussianWave.Process.IndependentTypical
```

[GaussianWave.lean](GaussianWave.lean) is the single public import. Internal module paths may change. [lean-toolchain](lean-toolchain) pins Lean 4.24.0. [lakefile.toml](lakefile.toml) pins [mathlib at f897ebcf](https://github.com/leanprover-community/mathlib4/commit/f897ebcf72cd16f89ab4577d0c826cd14afaafc7). The [Lake manifest](lake-manifest.json) records all nine Git revisions. Keep it in the checkout and skip `lake update` when reproducing a release. The [CI workflow](.github/workflows/verify.yml) runs the same verification script on Linux.
