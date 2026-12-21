#!/usr/bin/env python3
"""Build the library, check its statements and axioms, and replay the kernel.

From a new extraction run 'lake exe cache get' in formal/ first. A local
dependency store is sufficient after that step. This checker does not use
the supplied verification logs. Lake may retrieve missing dependencies.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
LIB = "Nonclassical"
AUDITS = ["Nonclassical/Checks.lean","Nonclassical/MultiplicityChecks.lean","Nonclassical/ReductionChecks.lean","Nonclassical/TwoChecks.lean","Nonclassical/IncidenceChecks.lean","Nonclassical/PruningChecks.lean","Nonclassical/SwitchChecks.lean","Nonclassical/IncidenceControls.lean","Nonclassical/FlatChecks.lean","Nonclassical/StrictChecks.lean","Nonclassical/SpectrumChecks.lean","Nonclassical/EightLocalChecks.lean","Nonclassical/EightChecks.lean","Nonclassical/SevenMatrixChecks.lean","Nonclassical/SevenControl.lean","Nonclassical/SevenLocalChecks.lean","Nonclassical/SevenChecks.lean","Nonclassical/EightMaximumChecks.lean","Nonclassical/LowerChecks.lean"]
REQUIRED = {"Nonclassical.upper", "Nonclassical.angle", "Nonclassical.problem16", "Nonclassical.Checks.problem16_check", "Nonclassical.l_mult", "Nonclassical.p_mult", "Nonclassical.Checks.p_mult_check", "Nonclassical.p_two", "Nonclassical.p_two_asymptotic", "Nonclassical.p_reduce", "Nonclassical.p_reduce_labels", "Nonclassical.Checks.p_reduce_check", "Nonclassical.Checks.p_two_check", "Nonclassical.Checks.p_two_asymptotic_check", "Nonclassical.Incidence.l_inc", "Nonclassical.Incidence.complex_injective_of_mod", "Nonclassical.rank_reduction_ge", "Nonclassical.catalogue_reduction", "Nonclassical.Incidence.changes_of_basis", "Nonclassical.fixed_spectrum", "Nonclassical.Incidence.Eight.spectrum", "Nonclassical.Incidence.Eight.attainable", "Nonclassical.Checks.obstruction_check", "Nonclassical.Checks.transversal_check", "Nonclassical.strict_upper", "Nonclassical.t_strict", "Nonclassical.t_strict_spectral", "Nonclassical.analytic_seven", "Nonclassical.analytic_seven_deletion", "Nonclassical.seven_upper", "Nonclassical.four_deficit", "Nonclassical.five_gap", "Nonclassical.four_deficit_encard", "Nonclassical.Checks.strict_check", "Nonclassical.Checks.strict_spectral_check", "Nonclassical.Checks.seven_upper_check", "Nonclassical.Checks.four_deficit_check", "Nonclassical.eight_maximum", "Nonclassical.Checks.eight_maximum_check"}
REQUIRED.update({"Nonclassical.deficit_numeric","Nonclassical.deficit","Nonclassical.Checks.deficit_check"})
REQUIRED.update({"Nonclassical.p_lower", "Nonclassical.prime_power_lower", "Nonclassical.seven_maximum", "Nonclassical.nine_lower", "Nonclassical.nine_maximum_of_catalogue", "Nonclassical.Checks.seven_maximum_check", "Nonclassical.Checks.nine_maximum_check", "Nonclassical.Checks.prime_power_lower_check", "Nonclassical.Checks.precise_rays_check"})
REQUIRED.update({"Nonclassical.Checks.representative_check", "Nonclassical.Checks.species_spectrum_check"})
REQUIRED.update({"Nonclassical.Checks.representative_bases_check", "Nonclassical.Checks.more_than_eight_check", "Nonclassical.Checks.record_map_check"})
PERMITTED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def run(*args, cwd=HERE, verbose=True):
    if verbose:
        print("$", *args, flush=True)
    env = os.environ.copy()
    # Parallel import of many copies of Mathlib can exhaust a small machine.
    env.setdefault("LEAN_NUM_THREADS", "2")
    if "leanchecker" in args:
        env["LEAN_NUM_THREADS"] = "1"
    proc = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8")
    if verbose or proc.returncode:
        print(proc.stdout, end="", flush=True)
    require(proc.returncode == 0, f"command failed with return code {proc.returncode}")
    return proc.stdout


def main():
    pinned = (HERE / "lean-toolchain").read_text().strip().split(":v")[-1]
    require("version " + pinned + "," in run("lean", "--version"), "Lean version")
    manifest = HERE / "lake-manifest.json"
    initial = manifest.read_bytes()
    data = json.loads(initial)
    output = run("lake", "build", LIB, "Nonclassical.Multiplicity", "Nonclassical.Reduction", "Nonclassical.TwoAsymptotic", "Nonclassical.CatalogueReduction", "Nonclassical.SparseCertificates", "Nonclassical.FixedCompanions", "Nonclassical.EightWitness", "Nonclassical.StrictNumeric", "Nonclassical.StrictSets", "Nonclassical.SevenByDeletion", "Nonclassical.SevenUnitary", "Nonclassical.StrictSpectral", "Nonclassical.EightMaximum", "Nonclassical.EightSigns", "Nonclassical.LowerBounds")
    require(not re.search(r"\b(?:warning|error):", output), "unexpected diagnostic")
    require(initial == manifest.read_bytes(), "dependency manifest changed")
    for package in data["packages"]:
        loc = HERE / data["packagesDir"] / package["name"]
        commit = run("git", "rev-parse", "HEAD", cwd=loc, verbose=False).strip()
        require(commit == package["rev"], "dependency revision " + package["name"])
        print(package["name"], commit)

    seen = set()
    for file in AUDITS:
        args = ["lake", "env", "lean", "-DautoImplicit=false", "-DwarningAsError=true"]
        if file.startswith(LIB + "/"):
            args.extend(["-o", ".lake/build/lib/lean/" + file[:-5] + ".olean"])
        trace = run(*args, file)
        checks = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", trace, re.M)
        pure = re.findall(r"^'([^']+)' does not depend on any axioms$", trace, re.M)
        names = set(re.findall(r"^#print axioms (\S+)", (HERE / file).read_text(), re.M))
        require(names and {name for name, _ in checks} | set(pure) == names and
                len(checks) + len(pure) == len(names), "missing axiom diagnostics " + file)
        seen.update(pure)
        for name, assumptions in checks:
            require(set(assumptions.split(", ")) <= PERMITTED, "axioms of " + name)
            seen.add(name)
    require(REQUIRED <= seen, "missing declarations " + repr(REQUIRED - seen))
    wanted = {LIB} | {LIB + "." + p.stem for p in (HERE / LIB).glob("*.lean")}
    replay = run("lake", "env", "leanchecker", "--verbose", LIB)
    modules = set(re.findall(r"^replaying (\S+)", replay, re.M))
    require(wanted <= modules, "missing kernel checks " + repr(wanted - modules))
    print("PASS", LIB, len(seen), "declarations,", len(wanted), "modules")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError) as err:
        sys.exit(f"FAILED: {err}")
