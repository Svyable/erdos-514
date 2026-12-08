#!/usr/bin/env python3
"""Export the substantive 514(ii) proof to a fresh, contained Lake project.

This is a candidate module port, NOT a verified publication until its own
build, axiom audit and independent replay pass. It reads a fixed Git tree,
not the working tree, and never modifies the original proof repository.
"""
import argparse
import hashlib
import json
import re
import subprocess
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = "experiments/tauceti-l15/"
MODULE = re.compile(r"(?m)^module[ \t]*$")
IMPORT = re.compile(r"(?m)^(?:(?:public|private|meta)[ \t]+)*import[ \t]+[^\n]+$")
NAME = re.compile(r"[A-Za-z_][A-Za-z_0-9]*(?:\.[A-Za-z_][A-Za-z_0-9]*)*")


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def read_source(rev: str, path: str) -> bytes:
    entry = git("ls-tree", rev, "--", path).decode().strip()
    if not entry.startswith("100644 blob ") and not entry.startswith("100755 blob "):
        raise ValueError(f"Not a regular tracked file: {path}")
    return git("show", f"{rev}:{path}")


def module_port(text: str) -> str:
    if MODULE.search(text):
        return text
    imports = list(IMPORT.finditer(text))
    if not imports or re.search(r"(?m)^prelude\b", text):
        raise ValueError("Unexpected legacy module layout; inspect manually")
    # Keep copyright headers, imports, and every proof body. Export legacy
    # declarations and definition bodies explicitly under the module system.
    start, end = imports[0].start(), imports[-1].end()
    header = text[start:end]
    header = re.sub(r"(?m)^import[ \t]+", "public import ", header)
    return (text[:start] + "module\n\n" + header +
            "\n\n@[expose] public section\n" + text[end:])


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ref", default="HEAD")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    rev = git("rev-parse", "--verify", args.ref + "^{commit}").decode().strip()
    dest = args.output.resolve()
    if dest == ROOT or ROOT in dest.parents and dest.parts[len(ROOT.parts)] != "publication-stage":
        raise ValueError("Use a new external directory or publication-stage inside the checkout")
    if dest.exists():
        raise FileExistsError(dest)
    original = read_source(rev, PACKAGE + "lakefile.toml").decode()
    libs = tomllib.loads(original)["lean_lib"]
    roots = [lib for lib in libs if lib.get("srcDir") == "../.."]
    assert len(roots) == 1 and roots[0]["name"] == "Erdos514"
    assert original.count('srcDir = "../.."') == 1
    modules = roots[0]["roots"]
    assert len(modules) == len(set(modules))
    assert all(NAME.fullmatch(m) for m in modules)
    records = {}
    dest.mkdir(parents=True)

    def write(path: str, data: bytes, source: str | None = None,
              before: bytes | None = None) -> None:
        target = dest / path
        if target.exists():
            raise FileExistsError(target)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        records[path] = {
            "source": source, "source_sha256": digest(before) if before is not None else None,
            "output_sha256": digest(data), "changed": before != data,
        }

    for mod in modules:
        path = mod.replace(".", "/") + ".lean"
        raw = read_source(rev, path)
        write(path, module_port(raw.decode()).encode(), path, raw)
    for path in ["TauL15.lean", "TauL15End.lean", "Audit.lean"]:
        raw = read_source(rev, PACKAGE + path)
        ported = module_port(raw.decode())
        if path == "TauL15.lean":
            # Tau Ceti's legacy imports exposed transitive Mathlib declarations.
            # Under the module system these need an explicit public import:
            # continuity, connectedness instances and maximum-modulus lemmas.
            ported = ported.replace("module\n", "module\n\npublic import Mathlib\n", 1)
        write(path, ported.encode(), PACKAGE + path, raw)

    # The registry forbids project-local transitive Challenge imports.
    # Duplicate the independent definition block in the two compared modules,
    # rather than importing LengthStatement from either.
    statement_raw = read_source(rev, PACKAGE + "LengthStatement.lean")
    statement = statement_raw.decode()
    assert statement.startswith("import Mathlib\n")
    prefix = statement.removesuffix("\n")
    # Make the standalone statement readable without the proof development.
    docs = {
        "def Escape": "/-- A continuous path whose modulus tends to infinity as time tends to infinity. -/",
        "def UnitSpeed": "/-- Arc-length parametrization on nonnegative time, expressed by exact variation on compact intervals. -/",
        "noncomputable def CircleMaximum": "/-- Maximum modulus on the circle of radius r (for nonnegative r). -/",
        "noncomputable def TotalDiskLength": "/-- Full length in the open disk, counting repeated visits, as Lebesgue measure of nonnegative times inside it. -/",
        "def LengthStatement": "/-- A single arc-length escape path has superpolynomial growth and a simultaneous little-o length bound for every positive exponent. -/",
    }
    for declaration, doc in docs.items():
        assert prefix.count("\n" + declaration) == 1
        prefix = prefix.replace("\n" + declaration, "\n" + doc + "\n" + declaration)

    # Exact declaration names and definition bodies from Formal Conjectures
    # PR 8514, head a6dd96d3554a3d28b305f294e700744e52c20030.
    # The weaker big-O statement follows by specializing delta to 1.
    upstream = """
namespace Erdos1115

/-- Exact variation on each nonnegative compact interval equals elapsed time. -/
def IsArcLengthParam (γ : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)

/-- Lebesgue measure of nonnegative times inside the open disk; counts all visits. -/
noncomputable def lengthInDisc (γ : ℝ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r}

end Erdos1115

namespace Erdos514

/-- Continuous escape to infinity. -/
def IsPathToInfinity (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Tendsto (fun t ↦ ‖γ t‖) atTop atTop

/-- Maximum modulus on a circle. -/
noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

/-- The exact upstream full-disc big-O variant of Erdős 514(ii).
The same superpolynomial escape path works for every positive exponent. -/
theorem erdos_514.variants.length_bound :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, Erdos1115.IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t ↦ ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          Erdos1115.lengthInDisc γ r ≤ ENNReal.ofReal (C * maxModulus f r ^ ε) := """
    upstream_proof = """by
  intro f hf ht
  obtain ⟨γ, hs, he, hg, hb⟩ := LengthPublication.length_variant f hf ht
  refine ⟨γ, hs, he, hg, ?_⟩
  intro ε hε
  exact ⟨1, zero_lt_one, hb ε hε 1 zero_lt_one⟩
"""
    for name, extra_import, proof in [
        ("LengthChallenge", "", "by\n  sorry"),
        ("LengthSolution", "public import TauL15End\n", "Erdos514.TauL15.erdos514_ii"),
    ]:
        body = prefix.replace("import Mathlib\n", "module\n\npublic import Mathlib\n" +
                              extra_import + "\n@[expose] public section\n", 1)
        body += "\n\nnamespace Erdos514.LengthPublication\n\n"
        body += "theorem length_variant : LengthStatement := " + proof + "\n"
        body += "\nend Erdos514.LengthPublication\n"
        if name == "LengthChallenge":
            body += upstream + "by\n  sorry\n"
        else:
            # TauL15End already imports the exact public Erdos514 definitions
            # from Erdos514.Defs. Do not redeclare them in the Solution.
            # Comparator independently checks their values against Challenge.
            start = upstream.index("/-- Continuous escape to infinity. -/")
            end = upstream.index("/-- The exact upstream full-disc big-O variant")
            body += upstream[:start] + upstream[end:] + upstream_proof
        if name == "LengthSolution":
            body += "\n#print axioms Erdos514.LengthPublication.length_variant\n"
            body += "#print axioms erdos_514.variants.length_bound\n"
        body += "\nend Erdos514\n"
        write(name + ".lean", body.encode(), PACKAGE + "LengthStatement.lean", statement_raw)

    lake = original.replace('srcDir = "../.."', 'srcDir = "."')
    lake = re.sub(r'\n\[\[lean_lib\]\]\nname = "LengthStatement"\n', "\n", lake)
    lake = lake.replace('defaultTargets = ["TauL15"]', 'defaultTargets = ["LengthSolution"]')
    write("lakefile.toml", lake.encode(), PACKAGE + "lakefile.toml", original.encode())
    for path in ["lean-toolchain", "lake-manifest.json", "lake-cache-config.toml"]:
        raw = read_source(rev, PACKAGE + path)
        write(path, raw, PACKAGE + path, raw)
    raw = read_source(rev, PACKAGE + "formalization.yaml")
    metadata = raw.decode()
    metadata = metadata.replace(
        "One unconditional theorem, with ordinary entire-function and transcendence",
        "Two compared declarations (one unconditional theorem and its exact upstream big-O consequence), with ordinary entire-function and transcendence")
    anchor = "\nacknowledgements:"
    assert metadata.count(anchor) == 1
    metadata = metadata.replace(anchor, """
    - source: "Formal Conjectures PR 8514, exact full-disc big-O variant"
      lean: "Erdos514.erdos_514.variants.length_bound"
      module: "LengthSolution"
      status: "adapted"
      note: "Exact upstream statement at a6dd96d3554a3d28b305f294e700744e52c20030; follows by specializing the little-o bound to delta = 1. Final independent replay pending."
""" + anchor)
    write("formalization.yaml", metadata.encode(), PACKAGE + "formalization.yaml", raw)
    config = json.loads(read_source(rev, PACKAGE + "comparator-length.json"))
    config.pop("external_kernels", None)
    config["enable_nanoda"] = True
    config["theorem_names"].append("Erdos514.erdos_514.variants.length_bound")
    config["definition_names"].extend([
        "Erdos1115.IsArcLengthParam", "Erdos1115.lengthInDisc",
        "Erdos514.IsPathToInfinity", "Erdos514.maxModulus",
    ])
    write("comparator.json", (json.dumps(config, indent=2) + "\n").encode(),
          PACKAGE + "comparator-length.json")
    license_text = read_source(rev, "LICENSE")
    write("LICENSE", license_text, "LICENSE", license_text)
    write(".gitignore", b".lake/\n*.olean\n*.ilean\n")
    write("README.md", (
        "# Erdős 514(ii) — contained publication candidate\n\n"
        f"Source repository: https://github.com/Svyable/erdos-514\n"
        f"Source commit: {rev}\n\n"
        "Contains the substantive proof closure and all original attribution in "
        "the copied source, not merely a reference to an external theorem. "
        "Legacy modules are mechanically ported; the exported snapshot must "
        "pass its own checks before registry submission.\n\n"
        "Build with the pinned toolchain and manifest. For Tau Ceti cache "
        "mappings use LAKE_CONFIG=$PWD/lake-cache-config.toml; then build "
        "LengthSolution and LengthChallenge and run lake comparator.\n"
    ).encode())

    # Inspect the complete candidate source tree (not just compiled targets).
    for p in dest.rglob("*.lean"):
        data = p.read_bytes()
        assert not p.is_symlink() and MODULE.search(data.decode()), p
        assert len(data.splitlines()) <= 10000, p
    challenge = dest / "LengthChallenge.lean"
    assert len(challenge.read_bytes()) <= 100 * 1024
    assert len(challenge.read_bytes().splitlines()) <= 1000
    assert IMPORT.findall(challenge.read_text()) == ["public import Mathlib"]
    assert "LengthChallenge" not in (dest / "LengthSolution.lean").read_text()
    write("source-provenance.json", (json.dumps(
        {"source_commit": rev, "files": records}, indent=2, sort_keys=True
    ) + "\n").encode())
    print(f"Exported {len(records)} files from {rev} to {dest}")


if __name__ == "__main__":
    main()
