import IPRADerivations.Algebra.FiniteSeries.TowerMonicLift
import IPRADerivations.Algebra.FiniteSeries.WordDerivativeInverse
import IPRADerivations.Algebra.FiniteSeries.WordFieldFrobenius
import IPRADerivations.Algebra.FiniteSeries.WordRootLift

/-! # Embedding the computed lift of a root of unity

Use the full Frobenius period of the residue field to fix the original
generator. Both inverses used by the two Newton iterations are computed
from the field word and the order of the root. The parameter of the
larger tower still needs its own unit equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra (residueRelation)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis generatorRelation)
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.GRH

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- Evaluation at W is a homomorphism. The image of Z is a reduced
separated root of order H with the indicated value after projection. -/
def embedsRoot (q a r s F R S W Z H x B : PTm n) :=
  let Y := packedEval q F R S W a Z
  coeffHom packedEvalBody q a r s q F R S (packedEvalData q F R S W a) ⋏
    coeffScale q F one Y ≐ Y ⋏ coeffPower q F R S Y H ≐ coeffUnit q F R S ⋏
    separatedPowers q F R S Y H ⋏ inst2 (composeBody projectBody packedEvalBody) Y x ≐ B

omit [Coefficients] in
ipra_subst embedsRoot [subst_coeffHom,subst_packedEvalData,subst_packedEval,
  subst_coeffScale,subst_coeffPower,subst_coeffUnit,subst_separatedPowers,subst_inst2]

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [PackedMonicCoefficients]
  {p k f F G N D I E a U V H : PTm n}

theorem embed_root_at (S S₀ T T₀ : PTm n)
    (h : Γ ⊢[PRAAx] WordField.valid p a f) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le two F) (hFD : Γ ⊢[PRAAx] D * a ≐ F) (size : Γ ⊢[PRAAx] lt (succ F) N)
    (hG : Γ ⊢[PRAAx] le two G) (hGI : Γ ⊢[PRAAx] I * a ≐ G)
    (hI : Γ ⊢[PRAAx] le one I) (hIE : Γ ⊢[PRAAx] I + E ≐ D)
    (ha : Γ ⊢[PRAAx] le two a) (haN : Γ ⊢[PRAAx] lt a N)
    (width : Γ ⊢[PRAAx] le I (pw p a))
    (inv :
      let q := pw p k
      let R := generatorRelation q F (substitutionVector q F N (monicWordSeq p a f N) D (coeffScale q F p U))
      Γ ⊢[PRAAx] coeffMul q F R S U V ≐ coeffUnit q F R S)
    (hH : Γ ⊢[PRAAx] le one H) (div : Γ ⊢[PRAAx] dvd H (WordField.size p a)) :
    let A := monicWordSeq p a f N
    let q := pw p k
    let R := generatorRelation q F (substitutionVector q F N A D (coeffScale q F p U))
    let u := packedEval q F R S (basis q F one) a (derivativeInverse p a f)
    let W := newtonRoot q F R S (succ a) A (basis q F one) u (D * k)
    let rI := generatorRelation p G (substitutionVector p G N A I (coeffZero p G))
    let xI := pairT (pairT p F) (packedEvalData p G rI T (basis p G one) F)
    let wI := coeffPower p G rI T (basis p G one) (pw p a)
    Γ ⊢[PRAAx] embedsRoot q a (residueRelation p q a f) S₀ F R S W (rootAt p a f S₀ T₀ H k) H xI
      (packedEval p G rI T wI a (fieldRoot p a f f T₀ H)) := by
  intro A q R u W rI xI wI
  have rel := monic_word_seq_residue_relation p (pw p k) a f N (WordField.pos h)
    (le_base_pw hk) haN
  dsimp only [q,rootAt]
  ipra_rw [← rel] using [subst_embedsRoot,subst_liftedWordRoot]
  exact monic_word_seq_root_of_unity_embed p k f F G N D I E a S S₀ T T₀ U V zero
    (derivativeInverse p a f) a H (PowerResidue.inv H p) (fieldRoot p a f f T₀ H)
    (prime_of_test h.andE₁) hk hF hFD size hG hGI hI hIE ha haN h.andE₂.andE₂.andE₁ inv
    (monic_word_seq_derivative_inverse T₀ h ha haN) width (generator_frobenius_fixed T₀ h ha)
    hH (period_inverse h div) (field_root T₀ H h (.eqRefl f) hH div)

#print axioms embed_root_at

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
