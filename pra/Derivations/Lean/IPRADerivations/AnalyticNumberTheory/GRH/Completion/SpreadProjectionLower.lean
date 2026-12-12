import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadProjectionWindow

/-! Turn a lower bound on the Gram trace on a source subspace
into the cleared window inequality for its translate. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (positive positive_congr positive_add subst_positive)
open GaussianRationalHorner (qadd scalar_congr scalar_rescale)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalGaussianEmbedding (embed subst_embed scalar_recode_represents)
open SpreadGramEntries (Coordinates)
open SpreadMatrixTrace (tr subst_tr same assoc trace_eq)
open SpreadOrthogonalProjector (adjoint gram subst_gram)
open SpreadProjectionPairing (pairing orthogonal captured)
open SpreadProjectorGram (Projector window)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (d k A H : PTm n) :=
  embed (normalize (ZT.ofNat (A*H*k) - ZT.ofNat (d*H)) one)

def lower (C Q d k A H : PTm n) :=
  positive (qsub (tr (rightMap C Q d d d) d) (threshold d k A H))

ipra_subst threshold
ipra_subst lower

private theorem add_diff (a b c : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub a b) (qsub b c) ≐ qsub a c := by
  ipra_gauss_eq

theorem project (P Q Y L d k A H : PTm n)
    (hp : Γ ⊢[PRAAx] orthogonal P L) (hq : Γ ⊢[PRAAx] orthogonal Q d)
    (fixed : Γ ⊢[PRAAx] same (rightMap P (rightMap Y Q L d d) L L d) (rightMap Y Q L d d) L d)
    (lo : Γ ⊢[PRAAx] lower (gram Y L d) Q d k A H) :
    Γ ⊢[PRAAx] positive (qsub (pairing Y (rightMap P Y L L d) L d) (threshold d k A H)) := by
  have h := captured P Q Y L d hp hq fixed
  have e : Γ ⊢[PRAAx] tr (rightMap (gram Y L d) Q d d d) d ≐
      pairing Y (rightMap Y Q L d d) L d :=
    trace_eq (assoc (adjoint Y L d) Y Q d L d d)
  unfold lower at lo
  ipra_rw [e] at lo using [subst_positive,subst_qsub]
  exact positive_congr (add_diff _ _ _) (positive_add _ _ h lo)

theorem scaled (d k A H B : PTm n) :
    Γ ⊢[PRAAx] reads (threshold d k A H) ((ZT.ofNat (A*H*k) - ZT.ofNat (d*H))*ZT.ofNat B) B := by
  let a := ZT.ofNat (A*H*k) - ZT.ofNat (d*H)
  have h := scalar_recode_represents (Γ := Γ) (normalize a one) a one (normalize_preserves_value a one (le_refl _))
  exact scalar_congr (fst_pair _ _).eqSymm (ZT.derive rfl) (one_mul B) (scalar_rescale _ _ _ B h)

theorem window_bound (P : Projector) (X : Coordinates) (E Q Y L N g d k x D R A H : PTm n)
    (hP : Γ ⊢[PRAAx] SpreadProjectorSize.clears P E L N x D)
    (hX : Γ ⊢[PRAAx] SpreadTranslatedTable.clears X Y L d g x R)
    (hL : Γ ⊢[PRAAx] le one L) (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)
    (hp : Γ ⊢[PRAAx] orthogonal E L) (hq : Γ ⊢[PRAAx] orthogonal Q d)
    (fixed : Γ ⊢[PRAAx] same (rightMap E (rightMap Y Q L d d) L L d) (rightMap Y Q L d d) L d)
    (lo : Γ ⊢[PRAAx] lower (gram Y L d) Q d k A H) :
    let B := R*R*H
    Γ ⊢[PRAAx] zle (ZT.ofNat (D*(A*B*k))) (window P X L N g d x + ZT.ofNat (D*(d*B))) := by
  intro B
  have h := compare _ _ _ _ _ (Common.one_le_mul _ _ hR (Common.one_le_mul _ _ hR hD))
    (projected P X E Y L N g d x D R hP hX hL hD hR) (scaled d k A H _)
    (project E Q Y L d k A H hp hq fixed lo)
  unfold B
  ipra_zle zsl h

#print axioms window_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRealTrace
