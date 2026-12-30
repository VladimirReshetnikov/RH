import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianQuadraticPairingExponent
import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianUniformMinorAmplitudes

/-! # Exponential sums weighted by rotated minors

The matrices supplied by X, P and U may depend on both indices. Only
the dimensions, shifts and number of determinants must be uniform.
Their combined phase is independent of the summand and row. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMatrixRotation

open_ipra

open LeanProofs.IPRA.PairedSum (sndB)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadProjectionPairing (pairing)
open GaussianMinorProjection (uniform_rotation fits degree initialWeight datum profile
  familyCoefficients rotationBody fromLeft shared)
open GaussianRationalRightMapRank (rightMap)
open GaussianExponentialPolynomialSum (family family_at rowValue config)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalReciprocal (power)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTranslation (evaluate_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPolynomialExponential (scalarSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Programs for the two minor profiles and a rectangular quadratic pairing. -/
structure Data where
  left : PTm 2
  right : PTm 2
  ambient : PTm 2
  size : PTm 2
  shift : PTm 2
  count : PTm 1
  X : PTm 1
  P : PTm 1
  U : PTm 1
  C : PTm 1
  A : PTm 1
  B : PTm 1

def degreeSum (d : Data) (x : PTm n) :=
  ap2 (sumF (degree d.ambient d.size)) (inst1 d.count x) x

def weightSum (d : Data) (x : PTm n) :=
  ap2 (sumF (initialWeight d.shift d.size)) (inst1 d.count x) x

def width (d : Data) (x : PTm n) := succ (inst1 (bound d.A d.B) x)

def familyCode (d : Data) :=
  family (profile d.left d.size d.count) (profile d.right d.size d.count)
    (familyCoefficients d.left d.right d.ambient d.size d.count) (quadratic d.X d.P d.U d.C d.A d.B)

def minorProduct (d : Data) (j i x z : PTm n) :=
  qprod (rotationBody (fromLeft d.left) (sndB d.right) (shared d.ambient)
    (shared d.size) (shared d.shift)) (inst1 d.count x) (pairT z (datum j i x))

def argument (d : Data) (j i x z : PTm n) :=
  let y := datum j i x
  let c := inst1 d.C x
  let a := inst1 d.A x
  let b := inst1 d.B x
  pairing (inst1 d.P y) (rightMap (inst1 d.U y) (twist (inst1 d.X y) a b z) c a b) c b

def termValue (d : Data) (j i x z K : PTm n) :=
  qmul (minorProduct d j i x z) (scalarSum (argument d j i x z) K)

ipra_subst degreeSum
ipra_subst weightSum
ipra_subst width
ipra_subst minorProduct
ipra_subst argument
ipra_subst termValue

private theorem exp_congr (K : PTm n) {p q : PTm n} (h : Γ ⊢[PRAAx] p ≐ q) :
    Γ ⊢[PRAAx] scalarSum p K ≐ scalarSum q K := by
  ipra_congr_app scalarSum [h,.eqRefl K]

theorem term_rotation (d : Data) (j i x z K : PTm n)
    (h : Γ ⊢[PRAAx] fits d.ambient d.size (inst1 d.count x) x) :
    Γ ⊢[PRAAx] termValue d j i x z K ≐ qmul (power z (weightSum d x))
      (rowValue K (inst2 (familyCode d) j (pairT i (config (degreeSum d x) (width d x) x))) z) := by
  have e := family_at (Γ := Γ) (profile d.left d.size d.count) (profile d.right d.size d.count)
    (familyCoefficients d.left d.right d.ambient d.size d.count) (quadratic d.X d.P d.U d.C d.A d.B)
    (degreeSum d x) (width d x) j i x
  have amp := (congrFst e).eqTrans (fst_pair _ _)
  have arg := (congrSnd e).eqTrans (snd_pair _ _)
  have p := uniform_rotation d.left d.right d.shift j i z h
  have q := pairing_exponent (Γ := Γ) d.X d.P d.U d.C d.A d.B j i x z
  have det := p.eqTrans (qmul_congr (.eqRefl _) (evaluate_congr amp.eqSymm (.eqRefl z)))
  have res := (evaluate_congr arg (.eqRefl z)).eqTrans q
  exact (qmul_congr det (exp_congr K res.eqSymm)).eqTrans (qmul_associative _ _ _)

#print axioms term_rotation

end LeanProofs.IPRA.Analysis.GaussianMatrixRotation
