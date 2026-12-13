import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralOrthogonal

/-! The full ambient Gram matrix at the identity is exactly the principal matrix. This follows from the programmed packet for every source width up to the ambient dimension. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalFiberVandermonde (delta subst_delta)
open SpreadOrthogonalProjector (gram)
open SpreadPacketAction (byClass neutral subst_neutral)
open SpreadTranslatedTable (translate subst_translate)
open TerminalLatticeSample (packetProgram sampleKey subst_sampleKey)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exact_column (θ Z O H : PTm 1) (r : PTm 2) (W m i K G X y C d A j : PTm n)
    (key : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i K G X)
    (e : Γ ⊢[PRAAx] reads Z O H W m i y A)
    (ntrl : Γ ⊢[PRAAx] neutral r C y)
    (hk : Γ ⊢[PRAAx] le one K) (hg : Γ ⊢[PRAAx] le one G)
    (hx : Γ ⊢[PRAAx] le one X) (hj : Γ ⊢[PRAAx] lt j d) :
    let S := packetProgram (byClass (seed θ Z O H) r) θ
    Γ ⊢[PRAAx] column (translate S (K*C) d zero y) (K*C) A j := by
  dsimp only
  unfold column
  ipra_enter [ht] with [key,e,ntrl,hk,hg,hx,hj] using [subst_sampleKey,subst_reads,
    subst_neutral,subst_translate,subst_qmul,subst_naturalPoint,subst_cell,subst_delta]
  exact at_cell θ Z O H r _ _ _ _ _ _ _ _ _ _ _ _ key e ntrl hk hg hx ht hj

theorem principal (θ Z O H : PTm 1) (r : PTm 2) (W m i K G X y C d A j l : PTm n)
    (key : Γ ⊢[PRAAx] inst1 θ y ≐ sampleKey W m i K G X)
    (e : Γ ⊢[PRAAx] reads Z O H W m i y A)
    (ntrl : Γ ⊢[PRAAx] neutral r C y)
    (hk : Γ ⊢[PRAAx] le one K) (hg : Γ ⊢[PRAAx] le one G)
    (hx : Γ ⊢[PRAAx] le one X) (h : Γ ⊢[PRAAx] le d (K*C))
    (hj : Γ ⊢[PRAAx] lt j d) (hl : Γ ⊢[PRAAx] lt l d) :
    let S := packetProgram (byClass (seed θ Z O H) r) θ
    Γ ⊢[PRAAx] cell (gram (translate S (K*C) d zero y) (K*C) d) j l ≐
      qmul (naturalPoint (A*A)) (delta j l) :=
  exact_gram _ _ _ _ _ _ hj hl h
    (exact_column θ Z O H r _ _ _ _ _ _ _ _ _ _ _ key e ntrl hk hg hx hj)
    (exact_column θ Z O H r _ _ _ _ _ _ _ _ _ _ _ key e ntrl hk hg hx hl)

#print axioms exact_column
#print axioms principal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketLiteral
