import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSourceSeparation

/-! Price every p-free integer reading by the orbit spacings.
A single set of uncharged approximations now suffices to turn
the complex tests into the exact local row. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open RationalGaussianEmbedding (embed embed_congr scalarOne)
open TerminalCrossScalar (rows shaped subst_rows)
open TerminalGeneratorHankel (images)
open TerminalLatticeMixed (orbit action coordinates matched joint_error joint exactMoment height numerical)
open TerminalLatticeCyclic (moments subst_moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLatticeMixed (requestAt subst_requestAt subst_numerical testedTable
  samples samples_of_table)

open TerminalLatticeMixed (spacing cofactor scaled charged localRow price sampleAt subst_sampleAt)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalSupMetric (denominatorOf)
open TerminalLatticeJoint (charged_target)

def rowMargin (X m L : PTm n) := (one+one)*succ (TerminalLatticeMixed.charge X m L)
ipra_subst rowMargin

theorem rowMargin_pos (X m L : PTm n) : Γ ⊢[PRAAx] le one (rowMargin X m L) :=
  Common.one_le_mul _ _ (le_add_left _ _) (Common.one_le_succ _)

theorem price_paid (p X m j H L : PTm n) (hj : Γ ⊢[PRAAx] lt j L) :
    Γ ⊢[PRAAx] le (tolerance (spacing (orbit X m j) m))
      (price p X m j H (rowMargin X m L)) := by
  have a := TerminalLatticeMixed.paid X m L j hj
  have b : Γ ⊢[PRAAx] le (spacingGap (spacing (orbit X m j) m))
      (TerminalLatticeMixed.charge X m L) :=
    le_trans (Order.succ_le_succ (mul_le_mul_right _ (add_le_add_right _ (zero_le _)))) a
  refine le_trans (mul_le_mul_left _ (le_trans b (le_succ_self _))) ?_
  exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (le_add_left _ _))

theorem cofactor_row (p c F G m L H j B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hj : Γ ⊢[PRAAx] lt j L)
    (num : Γ ⊢[PRAAx] numerical G m B (targetTable F G m L) j
      (requestAt p c (rows F m) G m H (rowMargin (action c (rows F m) G m) m L) j))
    (s : Γ ⊢[PRAAx] sampleAt p c (rows F m) G B m H (rowMargin (action c (rows F m) G m) m L) j) :
    Γ ⊢[PRAAx] localRow p c (targetTable F G m L) m j := by
  unfold localRow
  ipra_enter [hi] with [hp,hj,num,s] using [Fermat.subst_prime,subst_rows,subst_integral]
  ipra_scope i sh Δ shifting [p,c,F,G,m,L,H,j,B]
  ipra_specialize num at i as e with [hi] using [numerical]
  unfold sampleAt at s
  ipra_specialize s at i as a with [hi] using [TerminalLatticeMixed.observed]
  let X := action c' (rows F' m') G' m'
  have h := price_paid p' X m' j' H' L' hj
  have hd := TerminalLatticeMixed.positive (Γ := Δ) (TerminalLatticeMixed.multiplier p' X m' j')
    m' H' _ (rowMargin_pos X m' L')
  have d := shared_error _ _ _ _ _ _ _ _ _ hd e
  refine unscale _ _ _ _ _ hp (RationalArithmetic.multiply_guard _ _) ?_ h d a
  exact le_congr (congrSucc (congrSnd (charged_target _ _ _ _ _ _ _ _ hi hj).eqSymm))
    (.eqRefl _) (TerminalLatticeMixed.spacing_bound _ _ _ _ hi)

#print axioms price_paid
#print axioms cofactor_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSource
