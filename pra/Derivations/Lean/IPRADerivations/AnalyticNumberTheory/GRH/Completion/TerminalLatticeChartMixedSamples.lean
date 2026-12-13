import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartMixedCofactor

/-! Independent observations of the charged conjugates. Each
power column is compared only once per label. This controls
the whole interval of mixed trace exponents. -/

set_option autoImplicit false
set_option maxHeartbeats 270000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Primes (prime)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_symmetric)
open RationalGaussianEmbedding (embed embed_congr)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalDeterminantPrimeIntegral (integral)
open RationalMatrixProductDeterminant (product product_cell product_cell_embedding)
open TerminalGeneratorCoefficients (small column)
open TerminalTraceRecovery (trace hankel)
open TerminalInverseColumn (read)
open TerminalLatticeChart (tracks)
variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalHorner (qmul)
open GaussianRationalPowerDifference (bounded_power_integer)
open GaussianRationalReciprocal (power bound_congr bounded_product_one_left)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open RationalIntegerNormalization (normalize)
open TerminalGeneratorHankel (images)
open TerminalGeneratorReadback (value)
open TerminalLatticeChart (nearInteger)

def conjugateBody : PTm 2 :=
  let A := fstT (var 1)
  let V := sndT (var 1)
  qmul (power (entry (fstT A) (var 0)) (sndT A)) (power (entry (fstT V) (var 0)) (sndT V))

def joint (B Y m i j : PTm n) :=
  GaussianRationalFiniteSum.sum conjugateBody m (pairT (pairT B i) (pairT Y j))

def matched (B Y Z m j R : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  distanceBounded (value (read (Syn.shift Z) (Syn.shift m)) (Syn.shift m) (entry (Syn.shift B) (var 0)))
    (power (entry (Syn.shift Y) (var 0)) (Syn.shift j)) one (Syn.shift R))

ipra_subst joint
ipra_subst matched [Syn.subst_shift,Syn.shift_subst]

theorem joint_at (B Y i j l : PTm n) :
    Γ ⊢[PRAAx] inst2 conjugateBody l (pairT (pairT B i) (pairT Y j)) ≐
      qmul (power (entry B l) i) (power (entry Y l) j) := by
  ipra_eval [conjugateBody]

theorem multiply_error (x y z H A R : PTm n) (hr : Γ ⊢[PRAAx] le one R)
    (hx : Γ ⊢[PRAAx] bounded x H one) (e : Γ ⊢[PRAAx] distanceBounded y z A R) :
    Γ ⊢[PRAAx] distanceBounded (qmul x y) (qmul x z) (H*A) R :=
  bound_congr (multiplication_difference _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left hr hx e)

theorem joint_error (B Y Z m i j H R : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hH : Γ ⊢[PRAAx] le one H) (hr : Γ ⊢[PRAAx] le one R)
    (hb : Γ ⊢[PRAAx] images B m H) (e : Γ ⊢[PRAAx] matched B Y Z m j R) :
    Γ ⊢[PRAAx] distanceBounded (moment B Z m i) (joint B Y m i j) (m * pw H m) R := by
  unfold moment joint
  ipra_qsum_dist (pw H m) R [hl] with [hi,hH,hr,hb,e]
  ipra_scope l sh Δ shifting [B,Y,Z,m,i,j,H,R]
  ipra_specialize hb at l as b with [hl] using [images]
  ipra_specialize e at l as d with [hl] using [matched]
  have u := bounded_radius_mono_one (pw_le_pw_exp hH (le_of_lt hi)) (bounded_power_integer _ _ _ b)
  exact distance_congr (term_at _ _ _ _ _).eqSymm (joint_at _ _ _ _ _).eqSymm
    (Common.mul_one_right _) (.eqRefl _) (multiply_error _ _ _ _ _ _ hr u d)

#print axioms joint_error

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeMixed
