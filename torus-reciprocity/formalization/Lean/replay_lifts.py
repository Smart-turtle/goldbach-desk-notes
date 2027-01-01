"""Compile the local files in dependency order under 'lake env python replay_lifts.py'."""
from pathlib import Path
import os, shutil, subprocess as sp, sys, re, tempfile
root = Path(__file__).resolve().parent
os.chdir(root)
modules = [
    "PrincipalUnits",
    "RestrictedKernel",
    "FrozenPoints",
    "Uniformizer",
    "FrozenFrob",
    "ValueRange",
    "ValuedBox",
    "Adelic",
    "Assembly",
    "FrozenReduction",
    "Nyll/AlgebraicCurves/Differentials/Kaehler/KaehlerRankOneTranscendental",
    "Nyll/AlgebraicCurves/Places/Basic",
    "Nyll/AlgebraicCurves/FunctionFields/Transcendence/IsAlgebraicAdjoinTranscendental",
    "Nyll/SchemeTheory/FunctionFields/AlgebraIsSeparableFinrankFieldRangeFrobeniusEq",
    "Nyll/SchemeTheory/FunctionFields/FrobeniusSubfield",
    "Nyll/SchemeTheory/FunctionFields/Valuations/PurelyInseparable",
    "Nyll/SchemeTheory/RingTheory/Dimension/SubalgebraNoetherianDimensionLEOne",
    "Nyll/SchemeTheory/RingTheory/Localization/InertiaDegree",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/AdicPower",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/Basic",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/ResidueField",
    "Nyll/AlgebraicCurves/Divisors/ClassGroup/ClassGroup",
    "Nyll/AlgebraicCurves/Places/Orders/PositiveOrderElement",
    "Nyll/AlgebraicCurves/Places/Restriction/ComapAlgebraMapNeTop",
    "Nyll/AlgebraicCurves/Places/RingEquiv",
    "Nyll/AlgebraicCurves/FunctionFields/Extensions/FiniteSimpleExtensions",
    "Nyll/ValuedFieldTheory/Valuation/Subring/Discrete/DVRAlgebraMapMemFinite",
    "Nyll/ValuedFieldTheory/Valuation/Subring/Discrete/DVRAlgebraMapMemSeparable",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/Henselian",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/ValuationTransport",
    "Nyll/AlgebraicCurves/FunctionFields/Transcendence/CurveOver",
    "Nyll/AlgebraicCurves/Places/Rational/Infinity",
    "Nyll/AlgebraicCurves/Divisors/Maps/Maps",
    "Nyll/AlgebraicCurves/Places/Rational/Basic",
    "Nyll/AlgebraicCurves/FunctionFields/Transcendence/SeparatingTranscendental",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/Complete",
    "Nyll/AlgebraicCurves/Divisors/Degree/DegreeArithmetic",
    "Nyll/AlgebraicCurves/Places/Residue/FiniteResidueFieldFiniteDimensional",
    "Nyll/AlgebraicCurves/Places/ValuationRings/OverDVR",
    "Nyll/AlgebraicCurves/Places/Rational/Classification",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncToValuationSubringEq",
    "Nyll/AlgebraicCurves/Places/ValuationRings/OrdEqNegLogValuationSubringEq",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/Extensions",
    "Nyll/AlgebraicCurves/Places/Orders/EqOrdAddHom",
    "Nyll/AlgebraicCurves/Places/Orders/MinpolyCoefficientOrder",
    "Nyll/AlgebraicCurves/Places/Ramification/FiberCenterResidueComparison",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncNeOfHeightOneSpectrum",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncSubsingletonSetOfNeOfHeightOneSpectrum",
    "Nyll/AlgebraicCurves/Places/Rational/FiniteOrder",
    "Nyll/AlgebraicCurves/Places/Rational/InfinityArithmetic",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/ValuationExtension",
    "Nyll/AlgebraicCurves/Places/Ramification/NegLogValuationFiberCenterEqOrd",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncFiniteSetOfOrdNeZero",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncDegreeEqZeroEqOrdAlgebraMap",
    "Nyll/ValuedFieldTheory/Valuation/DiscreteValuationField/ChevalleyExtension",
    "Nyll/AlgebraicCurves/Places/Ramification/LeOrdIffMemPowFiberCenter",
    "Nyll/AlgebraicCurves/Places/Orders/FiniteSetOfOrdNeZeroFiniteDimensional",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncDegreeEqZeroEqOrd",
    "Nyll/AlgebraicCurves/Places/Restriction/RestrictEq",
    "Nyll/AlgebraicCurves/Places/Ramification/RamificationIndexEqRamificationIdxFiberCenter",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncHasPrincipalDivisors",
    "Nyll/AlgebraicCurves/Places/Rational/RatFuncPlaceRatFuncTower",
    "Nyll/AlgebraicCurves/Places/Ramification/SumRamificationIndexMulInertiaDegFiberOver",
    "Nyll/AlgebraicCurves/FunctionFields/Rational/InstIsCurveOverRatFunc",
    "Nyll/AlgebraicCurves/Places/Orders/BasicTranscendental",
    "Nyll/AlgebraicCurves/Divisors/Principal/HasPrincipalDivisorsFiniteDimensional",
    "Nyll/AlgebraicCurves/Divisors/Principal/HasPrincipalDivisorsTranscendentalSeparable",
    "Nyll/AlgebraicCurves/FunctionFields/Transcendence/CurveTranscendental",
    "Nyll/AlgebraicCurves/FunctionFields/Transcendence/CurveTranscendentalPerfectField",
    "Nyll/ClassFieldTheory/AlgebraicFunctionFieldTheory/Fields/Curve",
    "FiniteLift",
    "NormalLift",
    "AllLifts",
    "LiftReduction",
    "LiftVerify"
]
lean = shutil.which("lean")
if not lean or not os.environ.get("LEAN_PATH"):
    sys.exit("Please run lake env python replay_lifts.py in this directory.")
version = sp.check_output([lean, "--version"], text=True)
print(version, flush=True)
if "version 4.36.0" not in version:
    sys.exit("This package is pinned to Lean 4.36.0.")
with tempfile.TemporaryDirectory(prefix="torus-replay-") as output:
    env = dict(os.environ, LEAN_PATH=str(output)+os.pathsep+os.environ["LEAN_PATH"])
    for m in modules:
        target = Path(output)/(m+".olean")
        target.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "--trust=0", "-j2", "--tstack=131072", "-DrelaxedAutoImplicit=false",
               "-o", str(target), m+".lean"]
        if m.startswith("Nyll/") or m in ['FiniteLift', 'NormalLift', 'AllLifts', 'LiftReduction', 'LiftVerify']:
            cmd.insert(2, "-DautoImplicit=false")
            if m.startswith("Nyll/"):
                cmd.insert(2, "-Dpp.unicode.fun=true")
        print("Checking "+m, flush=True)
        r = sp.run(cmd, env=env, stdout=sp.PIPE, stderr=sp.STDOUT)
        data = r.stdout.decode("utf-8", errors="replace")
        if data:
            print(data, end="" if data.endswith("\n") else "\n", flush=True)
        if r.returncode or not target.exists() or re.search(r"sorryAx|uses .sorry.|native_decide|\badmit\b",data):
            sys.exit("Failed: "+m)
        if m=="LiftVerify":
            queries = (root/"LiftVerify.lean").read_text(encoding="utf-8").count("#print axioms ")
            lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", data)
            if len(lists)!=queries or any(set(re.split(r",\s*",v.strip())) - {"Quot.sound","Classical.choice","propext"} for v in lists):
                sys.exit("Check the axiom report manually.")
            print("OK", len(lists), "axiom checks")
