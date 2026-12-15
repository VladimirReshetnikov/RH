import IPRADerivations.Algebra.FiniteSeries.WordDegreeBounds
import IPRADerivations.Algebra.FiniteSeries.ScaleResidue
import IPRADerivations.Algebra.FiniteSeries.ExponentialMap
import IPRADerivations.Algebra.FiniteSeries.ScaledEntrySum
import IPRADerivations.Algebra.FiniteSeries.OffsetDilation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightShift

/-! # Clearing an exponential by the degree of each address

For an argument of order at least two, the term of order m vanishes
below degree 2m. At every later address one can move the unused
clearing power outside the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open LeanProofs.IPRA.Analysis.ExponentialScalar (weight weight_shift)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_weight_shift (p k F d N A j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hj : Γ ⊢[PRAAx] le j d) (hm : Γ ⊢[PRAAx] le (m+m) j) :
    let q := pw p k
    Γ ⊢[PRAAx] jetScale q F N (weight p k d m) A ≐
      jetScale q F N (pw p (monus d j)) (jetScale q F N (weight p k j m) A) := by
  exact (jet_scale_residue _ _ _ _ _ _ hq (weight_shift p k d j m hp hj hm)).eqTrans
    (jet_scale_comp _ _ _ _ _ _ hq).eqSymm

theorem jet_main_shift (p k F R S X d N A j m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le one (pw p k))
    (hj : Γ ⊢[PRAAx] le j d) (hm : Γ ⊢[PRAAx] le (m+m) j) :
    Γ ⊢[PRAAx] jetMainTerm p k F R S X d N A m ≐
      jetScale (pw p k) F N (pw p (monus d j)) (jetMainTerm p k F R S X j N A m) :=
  jet_weight_shift _ _ _ _ _ _ _ _ hp hq hj hm

private theorem shift_at (p k F R S X d L A m i a b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L))
    (pay : Γ ⊢[PRAAx] le (m+m) (quo i (wordBlock d L)) ⟶ le b a ⋏ le (m+m) b) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X a N A m) i ≐
      coeffScale q F (pw p (monus a b)) (entry (jetMainTerm p k F R S X b N A m) i) := by
  intro q N
  ipra_cases (lt_or_le (quo i (wordBlock d L)) (m+m)) as [low,paid] with [hp,hA,hi,pay]
  · have small : _ ⊢[PRAAx] lt i (wordBlock d L * two * m) :=
      lt_congr (.eqRefl _) (by ipra_ring) (word_index_low d L (m+m) i low)
    refine (jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ hA hi small).eqTrans ?_
    exact ((scalar_right_congr _ _ _ (jet_main_below _ _ _ _ _ _ _ _ _ _ _ _ hA hi small)).eqTrans
      (scalar_zero_vec _ _ _)).eqSymm
  · have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
    have shift := jet_main_shift p k F R S X a N A b m hp hq (pay.impE paid).andE₁ (pay.impE paid).andE₂
    exact (entry_congr shift (.eqRefl _)).eqTrans (jet_scale_at _ _ _ _ _ _ hi)

theorem jet_main_degree (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (wordBlock d L)
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X d N A m) i ≐
      coeffScale q F (pw p (monus d j)) (entry (jetMainTerm p k F R S X j N A m) i) :=
  shift_at _ _ _ _ _ _ _ _ _ _ _ _ _ hp hA hi (.impI (.andI (word_degree_le d L i hi).wk .hyp0))

theorem exponential_degree (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (wordBlock d L)
    Γ ⊢[PRAAx] entry (jetExponential p k F R S X d N A m) i ≐
      coeffScale q F (pw p (monus d j)) (entry (jetExponential p k F R S X j N A m) i) := by
  intro q N j
  have hq := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  unfold jetExponential
  refine scaled_entry_sum jetMainBody jetMainBody _ _ _ _ _ _ _ _ hq hi ?_
  unfold j N
  ipra_enter [_hr] with [hp,hA,hi] using [subst_jetMainData,subst_jetVanish,subst_wordLength,
    subst_wordBlock,subst_prime,pw,quo]
  refine (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ (scalar_right_congr _ _ _
    (entry_congr (jet_main_at _ _ _ _ _ _ _ _ _ _) (.eqRefl _))).eqSymm
  exact jet_main_degree _ _ _ _ _ _ _ _ _ _ _ hp hA hi

theorem order_weight_at (p k F R S X d L A m i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hA : Γ ⊢[PRAAx] jetVanish (pw p k) F (wordLength d L) A (wordBlock d L * two))
    (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    let q := pw p k
    let N := wordLength d L
    let j := quo i (wordBlock d L)
    let T := jetMainTerm p k F R S X (m+m) N A m
    Γ ⊢[PRAAx] entry (jetMainTerm p k F R S X j N A m) i ≐
      entry (offsetDilation q F d L p (two*m) T) i := by
  intro q N j T
  refine Prf.eqTrans ?_ (offset_dilation_at _ _ _ _ _ _ _ _ hi).eqSymm
  have deg : Γ ⊢[PRAAx] two*m ≐ m+m := by ipra_ring
  ipra_rw [deg] using [subst_coeffScale,pw]
  exact shift_at _ _ _ _ _ _ _ _ _ _ _ _ _ hp hA hi (.impI (.andI .hyp0 (le_refl _)))

#print axioms jet_weight_shift
#print axioms jet_main_shift
#print axioms jet_main_degree
#print axioms exponential_degree
#print axioms order_weight_at

end LeanProofs.IPRA.Algebra.FiniteSeries
