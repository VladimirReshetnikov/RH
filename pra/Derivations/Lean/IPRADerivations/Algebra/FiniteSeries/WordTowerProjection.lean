import IPRADerivations.Algebra.FiniteSeries.TowerPrescribedPoly
import IPRADerivations.Algebra.FiniteSeries.TowerResidueHomLead
import IPRADerivations.Algebra.FiniteSeries.TowerKernelJet

/-! # Projection of a tower over a prescribed monic word

Reduce coefficients modulo p and send the generator to the generator.
The polynomial f encoded by the word may be arbitrary. The defining
relation f(Y)^D = pU descends to f(Y)^I = 0 for I ≤ D. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis
  (basis subst_basis generatorRelation subst_generatorRelation)
open LeanProofs.IPRA.AnalyticNumberTheory

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def towerPacket (p k a f N D U : PTm n) :=
  let q := pw p k
  let F := D*a
  generatorRelation q F (substitutionVector q F N (monicWordSeq p a f N) D (coeffScale q F p U))

def truncatedPacket (p a f N I : PTm n) :=
  let G := I*a
  generatorRelation p G (substitutionVector p G N (monicWordSeq p a f N) I (coeffZero p G))

def projectionData (p F G r T : PTm n) :=
  pairT (pairT p F) (packedEvalData p G r T (basis p G one) F)

omit [Coefficients] in
ipra_subst towerPacket [subst_generatorRelation,subst_substitutionVector,subst_monicWordSeq,subst_coeffScale,pw]
omit [Coefficients] in
ipra_subst truncatedPacket [subst_generatorRelation,subst_substitutionVector,subst_monicWordSeq,subst_coeffZero]
omit [Coefficients] in
ipra_subst projectionData [subst_packedEvalData,subst_pairT,subst_basis]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
  {p k a N D I : PTm n}

theorem tower_projection (f U S T : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hk : Γ ⊢[PRAAx] le one k) (ha : Γ ⊢[PRAAx] le two a)
    (hI : Γ ⊢[PRAAx] le one I) (width : Γ ⊢[PRAAx] le I D)
    (size : Γ ⊢[PRAAx] lt (succ (D*a)) N) :
    let q := pw p k
    let F := D*a
    let G := I*a
    let R := towerPacket p k a f N D U
    let r := truncatedPacket p a f N I
    Γ ⊢[PRAAx] le two q ⋏ lt R (pw q F) ⋏ lt r (pw p G) ⋏
      coeffHom (composeBody projectBody packedEvalBody) q F R S p G r T (projectionData p F G r T) := by
  have hq := le_trans hp (le_base_pw hk)
  have small := le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right a hI)
  have big := le_trans small (mul_le_mul_right a width)
  have haN := lt_of_le_of_lt (le_trans big (le_succ_self _)) size
  exact tower_residue_hom_prime_power p k (D*a) (I*a) N (monicWordSeq p a f N) D I
    (monus D I) a S T U hp hk (le_trans ha big) (.eqRefl _) size (le_trans ha small)
    (.eqRefl _) (eq_add_of_le width).eqSymm haN
    ((rem_of_eq (monic_word_seq_top p a f N haN)).eqTrans (Euler.rem_small hq hq))
    (monic_word_seq_high_dvd p a f N _)

#print axioms tower_projection

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
