#!/usr/bin/env python3
"""Cross-check LatticeEstimator.Eval (Lean 4) against malb/lattice-estimator (SageMath).

Usage:
    python3 scripts/crosscheck_sage.py [--sage /path/to/sage] [--estimator /path/to/lattice-estimator]
"""

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SAGE_DRIVER = r"""
import json, math, sys
sys.path.insert(0, sys.argv[1])
from estimator import LWE, SIS, NTRU, ND, RC
from estimator.schemes import (
    Kyber512, Kyber768, Kyber1024, Frodo640,
    NTRUHPS2048509Enc, NTRUHRSS701Enc,
    Falcon512_Unf, Falcon1024_Unf,
    Dilithium2_MSIS_WkUnf, Dilithium3_MSIS_WkUnf, Dilithium5_MSIS_WkUnf,
)
from estimator.sis_parameters import SISParameters
from estimator.ntru_parameters import NTRUParameters
from estimator.lwe_dual import matzov

def log2_rop(res):
    return round(math.log2(float(res["rop"])), 2)

out = {}

# SIS Euclidean
for name, p in [("Falcon512_Unf", Falcon512_Unf), ("Falcon1024_Unf", Falcon1024_Unf)]:
    r = SIS.lattice(p)
    out[f"{name} / sis_l2"] = {
        "log2_rop": log2_rop(r),
        "beta": int(r["beta"]),
        "d": int(r["d"]),
    }

# SIS LargeNorm (ZGSA)
p_ln = SISParameters(n=128, q=257, length_bound=1000, m=512, norm=2)
r_ln = SIS.large_norm(p_ln)
out["LargeNormTest / sis_large_norm"] = {
    "log2_rop": log2_rop(r_ln),
    "beta": int(r_ln["beta"]),
    "d": int(r_ln["d"]),
}

# SIS Infinity (Dilithium)
for name, p in [
    ("Dilithium2_MSIS_WkUnf", Dilithium2_MSIS_WkUnf),
    ("Dilithium3_MSIS_WkUnf", Dilithium3_MSIS_WkUnf),
    ("Dilithium5_MSIS_WkUnf", Dilithium5_MSIS_WkUnf),
]:
    r = SIS.lattice(p)
    out[f"{name} / sis_linf"] = {
        "log2_rop": log2_rop(r),
        "beta": int(r["beta"]),
        "zeta": int(r["zeta"]),
    }

# LWE Primal uSVP
for name, p in [
    ("Kyber512", Kyber512),
    ("Kyber768", Kyber768),
    ("Kyber1024", Kyber1024),
    ("Frodo640", Frodo640),
]:
    r = LWE.primal_usvp(p)
    out[f"{name} / primal_usvp"] = {
        "log2_rop": log2_rop(r),
        "beta": int(r["beta"]),
        "d": int(r["d"]),
    }

# LWE Primal BDD
for name, p in [("Kyber512", Kyber512), ("Frodo640", Frodo640)]:
    r = LWE.primal_bdd(p)
    out[f"{name} / primal_bdd"] = {
        "log2_rop": log2_rop(r),
        "beta": int(r["beta"]),
        "eta": int(r["eta"]),
        "d": int(r["d"]),
    }

# LWE Dual
for name, p in [
    ("Kyber512", Kyber512),
    ("Kyber768", Kyber768),
    ("Kyber1024", Kyber1024),
    ("Frodo640", Frodo640),
]:
    r = LWE.dual(p)
    out[f"{name} / dual"] = {
        "log2_rop": log2_rop(r),
        "beta": int(r["beta"]),
        "d": int(r["d"]),
    }

# LWE Dual Hybrid (MATZOV)
r_k512_dh = matzov(Kyber512)
out["Kyber512 / dual_hybrid"] = {
    "log2_rop": log2_rop(r_k512_dh),
    "beta": int(r_k512_dh["beta"]),
}

# Frodo640 dual_hybrid evaluated at exact MATZOV parameters (p=12, k_enum=12, k_fft=25, beta=474)
r_f640_dh = matzov.cost(474, Frodo640, p=12, k_enum=12, k_fft=25)
out["Frodo640 / dual_hybrid (point)"] = {
    "log2_rop": log2_rop(r_f640_dh),
    "beta": 474,
}

# NTRU Primal uSVP
for name, p in [("NTRUHPS2048509Enc", NTRUHPS2048509Enc), ("NTRUHRSS701Enc", NTRUHRSS701Enc)]:
    r = NTRU.primal_usvp(p)
    out[f"{name} / ntru_usvp"] = {
        "log2_rop": log2_rop(r),
        "beta": int(r["beta"]),
        "d": int(r["d"]),
    }

# Overstretched NTRU DSD (ZGSA, matrix geometry)
p_ov = NTRUParameters(n=113, q=512, Xs=ND.UniformMod(3), Xe=ND.UniformMod(3), ntru_type="matrix")
r_ov = NTRU.primal_dsd(p_ov, red_shape_model="zgsa")
out["OverstretchedNTRU(113,512) / ntru_dsd"] = {
    "log2_rop": log2_rop(r_ov),
    "beta": int(r_ov["beta"]),
    "d": int(r_ov["d"]),
}

print("JSON_RESULT:" + json.dumps(out))
"""

LEAN_DRIVER = r"""
import LatticeEstimator.Eval
import LatticeEstimator.Schemes

open LatticeEstimator
open LatticeEstimator.Eval
open LatticeEstimator.Schemes

def pLargeNorm : SISParameters :=
  { n := 128, q := 257, lengthBound := .rat 1000, m := some 512, norm := .euclidean, tag := "LargeNormTest" }

def pOverstretched : NTRUParameters :=
  { n := 113, q := 512, Xs := .uniformMod 3, Xe := .uniformMod 3, tag := "OverstretchedNTRU" }

def fmt2 (x : Float) : String :=
  let v := Float.round (x * 100.0) / 100.0
  toString v

#eval do
  let emit (k : String) (v : Float) (extra : String) :=
    IO.println s!"LEAN_ROW|{k}|{fmt2 v}|{extra}"

  let rF512 := evalSISEuclidean Falcon512_Unf
  emit "Falcon512_Unf / sis_l2" rF512.log2Rop s!"beta={rF512.beta} d={rF512.d}"
  let rF1024 := evalSISEuclidean Falcon1024_Unf
  emit "Falcon1024_Unf / sis_l2" rF1024.log2Rop s!"beta={rF1024.beta} d={rF1024.d}"

  let rLN := evalSISLargeNorm pLargeNorm
  emit "LargeNormTest / sis_large_norm" rLN.log2Rop s!"beta={rLN.beta} d={rLN.d}"

  for (name, p) in [("Dilithium2_MSIS_WkUnf", Dilithium2_MSIS_WkUnf),
                    ("Dilithium3_MSIS_WkUnf", Dilithium3_MSIS_WkUnf),
                    ("Dilithium5_MSIS_WkUnf", Dilithium5_MSIS_WkUnf)] do
    let r := evalSISInfinity p
    emit s!"{name} / sis_linf" r.log2Rop s!"beta={r.beta} {r.extra}"

  for (name, p) in [("Kyber512", Kyber512), ("Kyber768", Kyber768),
                    ("Kyber1024", Kyber1024), ("Frodo640", Frodo640)] do
    let r := evalPrimalUSVP p
    emit s!"{name} / primal_usvp" r.log2Rop s!"beta={r.beta} d={r.d}"

  for (name, p) in [("Kyber512", Kyber512), ("Frodo640", Frodo640)] do
    let r := evalPrimalBDD p
    emit s!"{name} / primal_bdd" r.log2Rop s!"beta={r.beta} d={r.d} {r.extra}"

  for (name, p) in [("Kyber512", Kyber512), ("Kyber768", Kyber768),
                    ("Kyber1024", Kyber1024), ("Frodo640", Frodo640)] do
    let r := evalLWEDual p
    emit s!"{name} / dual" r.log2Rop s!"beta={r.beta} d={r.d}"

  let rK512DH := evalDualHybridMATZOV Kyber512
  emit "Kyber512 / dual_hybrid" rK512DH.log2Rop s!"beta={rK512DH.beta} {rK512DH.extra}"
  let rF640DH := evalDualHybridMATZOV Frodo640
  emit "Frodo640 / dual_hybrid (point)" rF640DH.log2Rop s!"beta={rF640DH.beta} {rF640DH.extra}"

  for (name, p) in [("NTRUHPS2048509Enc", NTRUHPS2048509Enc), ("NTRUHRSS701Enc", NTRUHRSS701Enc)] do
    let r := evalPrimalUSVP p.toLWE
    emit s!"{name} / ntru_usvp" r.log2Rop s!"beta={r.beta} d={r.d}"

  let rOv := evalNTRUDSD pOverstretched
  emit "OverstretchedNTRU(113,512) / ntru_dsd" rOv.log2Rop s!"beta={rOv.beta} d={rOv.d}"
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--sage", default=shutil.which("sage") or os.path.expanduser("~/.local/bin/sage"))
    parser.add_argument("--estimator", default="/home/agent/.t3/projects/zircon/ext/lattice-estimator")
    parser.add_argument("--tol", type=float, default=1.5, help="Max allowed |Sage - Lean| difference in bits")
    args = parser.parse_args()

    repo_root = Path(__file__).resolve().parent.parent

    with tempfile.TemporaryDirectory() as tmp:
        sage_file = Path(tmp) / "run_sage.py"
        lean_file = Path(tmp) / "run_lean.lean"
        sage_file.write_text(SAGE_DRIVER)
        lean_file.write_text(LEAN_DRIVER)

        print("Running Sage reference estimator...", file=sys.stderr)
        sage_proc = subprocess.run(
            [args.sage, "-python", str(sage_file), args.estimator],
            capture_output=True, text=True, check=True,
        )
        sage_json = None
        for line in sage_proc.stdout.splitlines():
            if line.startswith("JSON_RESULT:"):
                sage_json = json.loads(line[len("JSON_RESULT:"):])
                break
        if sage_json is None:
            print("ERROR: failed to parse Sage output:\n" + sage_proc.stdout + sage_proc.stderr, file=sys.stderr)
            sys.exit(1)

        print("Running Lean LatticeEstimator.Eval...", file=sys.stderr)
        lean_cmd = ["leap", "env", "lean", str(lean_file)] if shutil.which("leap") else ["lake", "env", "lean", str(lean_file)]
        lean_proc = subprocess.run(
            lean_cmd, cwd=str(repo_root), capture_output=True, text=True, check=True,
        )
        lean_rows = {}
        for line in lean_proc.stdout.splitlines():
            if line.startswith("LEAN_ROW|"):
                _, key, val, extra = line.split("|", 3)
                lean_rows[key] = (float(val), extra)

        print("\n| Scheme / Attack | Sage log2(rop) | Lean log2(rop) | Δ (bits) | Notes |")
        print("|---|---:|---:|---:|---|")
        ok = True
        for key, sdata in sage_json.items():
            sval = sdata["log2_rop"]
            lval, lextra = lean_rows[key]
            diff = abs(sval - lval)
            status = "OK" if diff <= args.tol else "DIFF"
            if diff > args.tol:
                ok = False
            print(f"| `{key}` | {sval:.2f} | {lval:.2f} | {diff:.2f} | {status} ({lextra}) |")

        if not ok:
            sys.exit(1)


if __name__ == "__main__":
    main()
