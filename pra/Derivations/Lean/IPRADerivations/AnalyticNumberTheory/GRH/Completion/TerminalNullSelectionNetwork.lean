import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullRowFrame

/-! At the first site the block offset vanishes for all dimensions.
Thus a network with more rows or a larger height bound contains the
original rectangle of directions, with the same labels. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalSourceFamilyTable (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem network_stride_bound (m N M L Q : PTm n)
    (hm : Γ ⊢[PRAAx] le m M) (hN : Γ ⊢[PRAAx] le N L) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (directionStride m N) (Q * directionStride M L) :=
  le_trans (Order.succ_le_succ (pairT_mono hm hN))
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hQ))

theorem network_first_rectangle (p J b F m N M L Q : PTm n)
    (hm : Γ ⊢[PRAAx] le m M) (hN : Γ ⊢[PRAAx] le N L) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] directionRectangle (entry (kroneckerNetwork p J b F M L Q) zero)
      (kroneckerRows p J b F m N zero) m N := by
  ipra_rw [kronecker_site p J b F M L Q zero hQ] using [subst_directionRectangle]
  unfold directionRectangle directionRowEqual
  ipra_enter [hi,ha] with [hm,hN] using [subst_kroneckerRows,subst_cell]
  exact (kronecker_first _ _ _ _ _ _ _ _ (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hi hN)).eqTrans
    (kronecker_first _ _ _ _ _ _ _ _ ha hi).eqSymm

namespace FrameData

variable (a : FrameData n)

theorem covers_labels (hm : Γ ⊢[PRAAx] le a.family.rank a.m)
    (hN : Γ ⊢[PRAAx] le (horizon a.family.shape) a.N) (hQ : Γ ⊢[PRAAx] le one a.Q) :
    Γ ⊢[PRAAx] a.coversLabels :=
  network_stride_bound _ _ _ _ _ hm hN hQ

theorem first_rectangle (hm : Γ ⊢[PRAAx] le a.family.rank a.m)
    (hN : Γ ⊢[PRAAx] le (horizon a.family.shape) a.N) (hQ : Γ ⊢[PRAAx] le one a.Q) :
    let f := a.family
    Γ ⊢[PRAAx] directionRectangle (entry a.directions zero)
      (kroneckerRows a.p a.J f.radix a.degree f.rank (horizon f.shape) zero) f.rank (horizon f.shape) :=
  network_first_rectangle _ _ _ _ _ _ _ _ _ hm hN hQ

theorem first_selectors (H V : PTm n) (hm : Γ ⊢[PRAAx] le a.family.rank a.m)
    (hN : Γ ⊢[PRAAx] le (horizon a.family.shape) a.N) (hQ : Γ ⊢[PRAAx] le one a.Q)
    (same : Γ ⊢[PRAAx] selectorsPreserved a.p a.degree a.S H V (entry a.directions zero) a.m a.N) :
    let f := a.family
    Γ ⊢[PRAAx] selectorsPreserved a.p a.degree a.S H V
      (kroneckerRows a.p a.J f.radix a.degree f.rank (horizon f.shape) zero) f.rank (horizon f.shape) :=
  restrict_selectors _ _ _ _ _ _ _ _ _ _ _ same (a.first_rectangle hm hN hQ) hm hN

end FrameData

#print axioms network_stride_bound
#print axioms network_first_rectangle
#print axioms FrameData.covers_labels
#print axioms FrameData.first_rectangle
#print axioms FrameData.first_selectors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
