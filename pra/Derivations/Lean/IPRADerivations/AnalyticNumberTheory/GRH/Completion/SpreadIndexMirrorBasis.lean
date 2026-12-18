import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSupportBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairProjection

/-! # Conjugation with a fixed rational support

The template carries the group and response addresses, while the selected
support is shared. Its stored constants are real at every label even when a
companion search chooses a different address for the same number. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr stores)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianScalarColumnSelection (cell_congr)
open RationalBlockMatrices (subMat_at)
open RationalConstantMatrix (segment stored_buffer)
open RationalGaussianEmbedding (embed)
open TableAddress (addresses)
open TerminalGeneratorProjection (approx transport subst_target)
open TerminalLatticeCyclic (scale_positive)
open TerminalThetaPolynomial (response group support withSupport template_parts)
open MetricTactics (distance_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W D m i E B R N G X r x t a j L o Y : PTm n}

def attached (W U V N G X j : PTm n) := selected W (withSupport U V X j) N G X

ipra_subst attached [subst_selected,TerminalThetaPolynomial.subst_withSupport]

theorem support_target (F u : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (hx : Γ ⊢[PRAAx] lt x X) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] TerminalGeneratorProjection.target
      (get (pool F m L u) (cell (addresses o X r) x j)) m i ≐ embed (cell Y x j) := by
  have read := stored_buffer stored hx hj
  have e := (for_index _ _ read.andE₁).eqTrans read.andE₂
  have h : Γ ⊢[PRAAx] get (pool F m L u) (cell (addresses o X r) x j) ≐
      samples F (polynomial L (cell (addresses o X r) x j)) m u := pool_at _ _ _ _ _
  ipra_rw [h,e] using [subst_target,subst_samples]
  exact (unscaled _ _ _ _ i (scale_positive _ _ _) hi).eqTrans
    (constant_value _ _ _ (le_trans (Common.one_le_succ _) hi))

theorem attached_support (W U V N G j : PTm n) (hx : Γ ⊢[PRAAx] lt x X) :
    Γ ⊢[PRAAx] cell (support (attached W U V N G X j)) x zero ≐ get W (cell V x j) := by
  refine (read_support W _ _ _ _ _ hx).eqTrans (get_congr W ?_)
  exact (cell_congr (template_parts U V X j).andE₂.andE₂ (.eqRefl _) (.eqRefl _)).eqTrans
    ((subMat_at _ _ _ _ _ _ _ hx (le_refl one)).eqTrans
      (cell_congr (.eqRefl _) (zero_add _) (add_zero _)))

theorem conjugate_support (F u U U' N G : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (p : Γ ⊢[PRAAx] pairedPool (pool F m L u) D m i E B R)
    (hR : Γ ⊢[PRAAx] le one R) (hx : Γ ⊢[PRAAx] lt x X) (hj : Γ ⊢[PRAAx] lt j r) :
    let z := fun A => TerminalGeneratorProjection.target
      (cell (support (attached (pool F m L u) A (addresses o X r) N G X j)) x zero) m i
    Γ ⊢[PRAAx] approx (point (z U')) (z U) E B R := by
  intro z
  have v := support_target F u hi stored hx hj
  have h := paired_sample _ _ _ _ _ _ _ (cell (addresses o X r) x j) p
  have e := (point_congr v).eqTrans ((point_embed _).eqTrans v.eqSymm)
  exact transport (point_congr (target_congr _ _ (attached_support _ _ _ _ _ _ hx)))
    (target_congr _ _ (attached_support _ _ _ _ _ _ hx))
    (.andI (distance_congr e.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) (distance_refl hR)) h.andE₂)

theorem conjugate_response (U V j : PTm n)
    (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (ht : Γ ⊢[PRAAx] lt t G) (hx : Γ ⊢[PRAAx] lt x X) (ha : Γ ⊢[PRAAx] lt a N) :
    let z := fun A => TerminalGeneratorProjection.target (cell (response (attached W A V N G X j) t) x a) m i
    Γ ⊢[PRAAx] approx (point (z (mirror W D U N G X))) (z U) E B R := by
  have read (A : PTm n) := (read_response W (withSupport A V X j) N G X t x a ht hx ha).eqTrans
    (get_congr W (cell_congr (entry_congr (template_parts A V X j).andE₁ (.eqRefl _)) (.eqRefl _) (.eqRefl _)))
  exact paired_factor _ _ _ _ _ _ _ _ _ _ p (read U)
    ((read _).eqTrans (get_congr W (read_response (redirect W D) U N G X t x a ht hx ha)))

theorem conjugate_group (U V N X j : PTm n)
    (p : Γ ⊢[PRAAx] pairedPool W D m i E B R) (ht : Γ ⊢[PRAAx] lt t G) :
    let z := fun A => TerminalGeneratorProjection.target (cell (group (attached W A V N G X j)) t zero) m i
    Γ ⊢[PRAAx] approx (point (z (mirror W D U N G X))) (z U) E B R := by
  have read (A : PTm n) := (read_group W (withSupport A V X j) N G X t ht).eqTrans
    (get_congr W (cell_congr (template_parts A V X j).andE₂.andE₁ (.eqRefl _) (.eqRefl _)))
  exact paired_factor _ _ _ _ _ _ _ _ _ _ p (read U)
    ((read _).eqTrans (get_congr W (read_group (redirect W D) U N G X t ht)))

#print axioms support_target
#print axioms conjugate_support
#print axioms conjugate_response
#print axioms conjugate_group

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
