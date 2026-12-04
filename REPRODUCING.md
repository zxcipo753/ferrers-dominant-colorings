# Reproducing version 1.1.0

Compile the manuscript in the repository root with `tectonic paper.tex`. All the following commands start in `supplement/` (run `cd supplement` from the repository root).

## What Lean checks

`FerrersCutCore.lean` defines a six-block cover, its uncovered area, the three cut placements, and the frequency and cover hypotheses in Sections 2–4. `FerrersAllCuts.lean` proves `FerrersCuts.all27` for arbitrary positive group sizes of width at least the height, and any frequency vector satisfying those hypotheses. Its proof contains a branch for each of the 27 choices. `FerrersCutReduction.lean` verifies the subset maximization, the lower-bound identity and the direct/overflow representation of a supply.

The checks used Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`. The printed dependencies of `all27`, `allSubsetCuts_iff`, `nativeCut_iff` and `hubRouting_iff` are `propext`, `Classical.choice` and `Quot.sound`. The paper supplies the arguments from the matching-rank formula to the cover hypotheses, the application of integral maximum flow, and the detachment of block counts into individual cells.

From the unpacked directory, set `MATHLIB_PROJECT` to an absolute path to a Lake project with that Mathlib revision and a built cache. Run the following with Elan's Lake on the command path.

```sh
proof_cache=$(mktemp -d)
lake +leanprover/lean4:v4.33.1 --dir "$MATHLIB_PROJECT" env sh -ec '
    cd "$1"
    export LEAN_PATH="$2:$LEAN_PATH"
    lean --root=. -o "$2/FerrersCutCore.olean" FerrersCutCore.lean
    lean --root=. FerrersCutReduction.lean
    lean --root=. FerrersAllCuts.lean
' sh "$PWD" "$proof_cache"
```

## Four distinct row lengths

Use Python 3.10 or newer with assertions enabled. The two dilation checks need only its standard library. The boundary-completion check also needs NetworkX (tested with 3.6.1). The saved vectors contain integers, and checking them requires no mixed-integer solver.

```sh
python3 dilation_certificate.py check four-core-ray.json
python3 four-boundary-flow.py verify four-boundary-witnesses.json
python3 four_dilation_batch.py verify four-boundary-witnesses.json four-dilation-batch.json.gz
```

The first command verifies the six vectors in the manuscript's table. The second reconstructs the remaining six block totals from the supplied four boundary entries, checks all ten blocks, and repeats the completion grouped by frequency for 96 base templates. It also checks the two orientation conditions used to select these templates. The last command verifies the coefficient allocations for all positive magnifications of these 96 templates. It uses 1,737 integer vectors over 573 residue classes and the exceptional small scales. For each residue the margins are quadratic in the nonnegative residue index. The value and its first two forward differences suffice because the three binomial coefficients in the reconstruction are nonnegative integers.

## Full four-length census

From `supplement/`, enter `four-boundary-research/` and run the commands below with Python 3.10 or later, assertions enabled, and a C++17 compiler. The exact census and the coefficient checks need only the Python standard library. Mixed-integer search is unnecessary for replay.

```sh
cd four-boundary-research
c++ -std=c++17 -O2 short_side_census.cpp -o /tmp/ferrers-short-side
/tmp/ferrers-short-side 12 /tmp/ferrers-short-side.txt
python3 verify_short_side.py /tmp/ferrers-short-side.txt short-side-12.json.gz
c++ -std=c++17 -O2 rank_lift.cpp -o /tmp/ferrers-box
/tmp/ferrers-box 5 > /tmp/ferrers-box5.txt
python3 box_certificates.py verify /tmp/ferrers-box5.txt box5.json.gz
python3 verify_census.py /tmp/ferrers-box5.txt --cap 5
python3 prefix_checks.py
python3 check_exchange_trap.py
```

The primitive short-side census returns 1,432,335 templates in the finite range, with 25,020 left for replay and 187,559 verified coefficient vectors. The separate box census has 195,487 primitive templates and 12,822 requiring 77,964 coefficient vectors. Some templates belong to both censuses. Retain the directory structure when unpacking the source archive.
