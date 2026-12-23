import IPRADerivations.Algebra.FiniteSeries.MappedFourierCopies
import IPRADerivations.Algebra.FiniteSeries.WordRootEmbedding

/-! # Repeated Fourier tables along a root embedding and its projection

The coefficient homomorphism at the second step is supplied separately
from the equation for the projected root. Only the last table changes
the representative of the common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket

open_ipra
open LeanProofs.IPRA.Foundations.SequenceImageArray

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients]
  {n : ℕ} {Γ : List (Fm PTm n)} {q c r s F R S W Z H x B p G D T a b : PTm n}

/-- The original, embedded and projected tables agree under the two
maps and their composite. Each copy uses the same column labels. -/
theorem embed_fourier_copies (Q K w : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hp : Γ ⊢[PRAAx] le one p)
    (root : Γ ⊢[PRAAx] embedsRoot q c r s F R S W Z H x B)
    (proj : Γ ⊢[PRAAx] coeffHom (composeBody projectBody packedEvalBody) q F R S p G D T x)
    (same : Γ ⊢[PRAAx] rem a p ≐ rem b p) :
    let y := packedEvalData q F R S W c
    let Y := packedEval q F R S W c Z
    let Φ := composeBody projectBody packedEvalBody
    let A := copyMatrix q c Q H w (fourierTable q c r s Q H Z K a)
    let M := copyMatrix q F Q H w (fourierTable q F R S Q H Y K a)
    let C := copyMatrix p G Q H w (fourierTable p G D T Q H B K b)
    Γ ⊢[PRAAx] arrayImage packedEvalBody A M y (w*H) (Q*w) ⋏
      arrayImage Φ M C x (w*H) (Q*w) ⋏
      arrayImage (composeBody packedEvalBody Φ) A C (pairT y x) (w*H) (Q*w) := by
  intro y Y Φ A M C
  have first := array_image_fourier_copies packedEvalBody Q H K w root.andE₁
    (hom_scale_of_rem packedEvalBody hq hq root.andE₁ (.eqRefl (rem a q)))
    (monic_eval_at q F R S W c Z)
  have second := array_image_fourier_copies Φ Q H K w proj (hom_scale_of_rem Φ hq hp proj same)
    root.andE₂.andE₂.andE₂.andE₂
  refine .andI first (.andI second (array_image_trans _ _ _ ?_ first second))
  unfold composedAs y
  ipra_enter [] using [subst_pairT,subst_packedEvalData]
  exact (compose_body _ _ _ _ _).eqSymm

#print axioms embed_fourier_copies

end LeanProofs.IPRA.Algebra.FiniteSeries.WordPacket
