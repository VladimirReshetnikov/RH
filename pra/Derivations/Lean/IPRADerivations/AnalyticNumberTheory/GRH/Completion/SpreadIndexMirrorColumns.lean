import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexMirrorBasis

/-! # Conjugation through selected and auxiliary coordinates

The selected columns pair the translated entries and the projection
weights, retaining their rational support. Auxiliary columns use the
two factors directly. The same scalar tolerance serves both. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 10200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalConjugation (point point_congr point_mul)
open GaussianRationalConjugationFiniteOperations (point_sum point_body_at)
open GaussianScalarColumnSelection (cell_congr)
open RationalConstantMatrix (segment subst_segment)
open TableAddress (addresses subst_addresses)
open TerminalGeneratorProjection (approx subst_approx error subst_error transport multiply accumulate)
open TerminalGeneratorTranslate (at_body)
open TerminalGeneratorCoordinate (projected rate directRate term_at direct_term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {W D m i E B R N G X r t a j L o Y : PTm n}

theorem fixed_sum (F u U : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (p : Γ ⊢[PRAAx] pairedPool (pool F m L u) D m i E B R)
    (hR : Γ ⊢[PRAAx] le one R) (ht : Γ ⊢[PRAAx] lt t G)
    (ha : Γ ⊢[PRAAx] lt a N) (hj : Γ ⊢[PRAAx] lt j r) :
    let W := pool F m L u
    let sum := fun A => TerminalGeneratorTranslate.sum (attached W A (addresses o X r) N G X j) m i t a X
    Γ ⊢[PRAAx] approx (point (sum (mirror W D U N G X))) (sum U)
      (X*error E E B B) (X*(B*B)) R := by
  dsimp only [TerminalGeneratorTranslate.sum]
  refine transport (point_sum _ _ _) (.eqRefl _) ?_
  refine accumulate _ _ _ _ _ _ _ _ hR ?_
  ipra_enter [hx] with [p,hR,ht,ha,hj,hi,stored] using [subst_pairedPool,subst_approx,subst_mirror,
    subst_pool,subst_attached,subst_addresses,subst_stores,subst_segment,TerminalGeneratorTranslate.subst_data,
    subst_error]
  ipra_scope x sh Δ shifting [F,u,U,o,X,r,j,N,G]
  rw [point_body_at]
  exact transport ((point_congr (at_body _ _ _ _ _ _)).eqTrans (point_mul _ _)) (at_body _ _ _ _ _ _)
    (multiply hR (conjugate_response U' (addresses o' X' r') j' p ht hx ha)
      (conjugate_support F' u' U' _ N' G' hi stored p hR hx hj))

theorem fixed_projection (F u U G : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (stored : Γ ⊢[PRAAx] stores L o (segment Y X r (pred m)))
    (p : Γ ⊢[PRAAx] pairedPool (pool F m L u) D m i E B R)
    (hR : Γ ⊢[PRAAx] le one R) (ha : Γ ⊢[PRAAx] lt a N) (hj : Γ ⊢[PRAAx] lt j r) :
    let W := pool F m L u
    let z := fun A => projected (attached W A (addresses o X r) N G X j) m i a G X
    Γ ⊢[PRAAx] approx (point (z (mirror W D U N G X))) (z U) (rate E B G X) (G*((X*(B*B))*B)) R := by
  dsimp only [projected,rate]
  refine transport (point_sum _ _ _) (.eqRefl _) ?_
  refine accumulate _ _ _ _ _ _ _ _ hR ?_
  ipra_enter [ht] with [p,hR,ha,hj,hi,stored] using [subst_pairedPool,subst_approx,subst_mirror,
    subst_pool,subst_attached,subst_addresses,subst_stores,subst_segment,TerminalGeneratorCoordinate.subst_data,
    subst_error]
  ipra_scope t sh Δ shifting [F,u,U,o,X,r,j,N]
  rw [point_body_at]
  exact transport ((point_congr (term_at _ _ _ _ _ _)).eqTrans (point_mul _ _)) (term_at _ _ _ _ _ _)
    (multiply hR (fixed_sum F' u' U' hi stored p hR ht ha hj)
      (conjugate_group U' (addresses o' X' r') N' X' j' p ht))

private theorem direct_first (W U : PTm n) (ht : Γ ⊢[PRAAx] lt t G) (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] cell (fstT (direct W U N G)) t a ≐ get W (cell (fstT U) t a) :=
  (cell_congr (fst_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans (matrix_at _ _ _ _ _ _ ht ha)

private theorem direct_second (W U N : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] cell (sndT (direct W U N G)) t zero ≐ get W (cell (sndT U) t zero) :=
  (cell_congr (snd_pair _ _) (.eqRefl _) (.eqRefl _)).eqTrans (matrix_at _ _ _ _ _ _ ht (le_refl one))

theorem mirror_direct (U G : PTm n)
    (p : Γ ⊢[PRAAx] pairedPool W D m i E B R)
    (hR : Γ ⊢[PRAAx] le one R) (ha : Γ ⊢[PRAAx] lt a N) :
    let z := fun A => TerminalGeneratorCoordinate.direct (direct W A N G) m i a G
    Γ ⊢[PRAAx] approx (point (z (direct (redirect W D) U N G))) (z U) (directRate E B G) (G*(B*B)) R := by
  dsimp only [TerminalGeneratorCoordinate.direct,directRate]
  refine transport (point_sum _ _ _) (.eqRefl _) ?_
  refine accumulate _ _ _ _ _ _ _ _ hR ?_
  ipra_enter [ht] with [p,hR,ha] using [subst_pairedPool,subst_approx,subst_direct,subst_redirect,
    TerminalGeneratorCoordinate.subst_data,subst_error]
  ipra_scope t sh Δ shifting [U,W,D,N,G]
  rw [point_body_at]
  have l := paired_factor _ _ _ _ _ _ _ _ _ _ p (direct_first W' U' ht ha)
    ((direct_first W' _ ht ha).eqTrans (get_congr W' (direct_first (redirect W' D') U' ht ha)))
  have r := paired_factor _ _ _ _ _ _ _ _ _ _ p (direct_second W' U' N' ht)
    ((direct_second W' _ N' ht).eqTrans (get_congr W' (direct_second (redirect W' D') U' N' ht)))
  exact transport ((point_congr (direct_term_at _ _ _ _ _)).eqTrans (point_mul _ _))
    (direct_term_at _ _ _ _ _) (multiply hR l r)

#print axioms fixed_projection
#print axioms mirror_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
