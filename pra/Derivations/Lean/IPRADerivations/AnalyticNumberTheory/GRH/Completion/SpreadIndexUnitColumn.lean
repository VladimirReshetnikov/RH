import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUnitRead

/-! The coordinate response selects one entry of the stored basis.
Every coordinate beyond the support dimension contributes zero. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (stores subst_stores)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteSum (termsEqual)
open GaussianRationalHorner (qzero)
open GaussianRationalMatrixFiniteSums (deltaSum delta_body_at sum_delta_outside)
open GaussianRationalSyntheticDivision (qmul_congr qzero_canonical)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianTranslatedNonconstant (recode_eq)
open RationalConstantMatrix (segment subst_segment)
open RationalGaussianEmbedding (embed embed_canonical subst_embed)
open TableAddress (addresses subst_addresses)
open TerminalGeneratorCoordinate (projected term_at)
open TerminalGeneratorTranslate (at_body)
open TerminalThetaPolynomial (support)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {F u B X o r L j Y p : PTm n}

private def entryBody : PTm 2 := embed (cell (fstT (var 1)) (var 0) (sndT (var 1)))

private theorem entry_at (Y x j : PTm n) :
    Γ ⊢[PRAAx] inst2 entryBody x (pairT Y j) ≐ embed (cell Y x j) := by
  ipra_eval [entryBody,subst_embed,subst_cell]

def unitColumn (F L u B X r o p j : PTm n) :=
  unitAttached (pool F one L u) B X p (addresses o X r) j

ipra_subst unitColumn [subst_unitAttached,subst_pool,subst_addresses]

theorem unit_sum (p : PTm n) (h : Γ ⊢[PRAAx] unitLookup (pool F one L u) B)
    (s : Γ ⊢[PRAAx] stores L o (segment Y X r (pred one))) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] TerminalGeneratorTranslate.sum (unitColumn F L u B X r o p j) one zero zero zero X ≐
      deltaSum entryBody X p (pairT Y j) := by
  apply GaussianRationalFiniteSum.sum_congr_bounded
  unfold termsEqual
  ipra_enter [hx] with [h,s,hj] using [subst_pool,subst_unitLookup,subst_stores,subst_segment,
    TerminalGeneratorTranslate.subst_data,subst_unitColumn]
  ipra_scope x sh Δ shifting [F,L,u,B,X,r,o,p,j,Y]
  let U := unitColumn F' L' u' B' X' r' o' p' j'
  have w : Δ ⊢[PRAAx] TerminalGeneratorProjection.target (cell (support U) x zero) one zero ≐
      embed (cell Y' x j') :=
    (target_congr _ _ (attached_support _ _ _ _ _ _ hx)).eqTrans
      (support_target F' u' (le_refl one) s hx hj)
  exact (at_body U one zero zero zero x).eqTrans
    ((qmul_congr (unit_response_value _ _ _ h hx) (w.eqTrans (entry_at _ _ _).eqSymm)).eqTrans
      (delta_body_at entryBody p' x (pairT Y' j')).eqSymm)

private theorem projected_of_sum {a : PTm n} (h : Γ ⊢[PRAAx] unitLookup (pool F one L u) B)
    (e : Γ ⊢[PRAAx] TerminalGeneratorTranslate.sum (unitColumn F L u B X r o p j) one zero zero zero X ≐ a)
    (ha : Γ ⊢[PRAAx] GaussianRationalHorner.canonical a) :
    Γ ⊢[PRAAx] projected (unitColumn F L u B X r o p j) one zero zero one X ≐ a :=
  GaussianRationalFiniteSum.sum_singleton _ _ ((term_at _ one zero zero X zero).eqTrans
    ((qmul_congr e (unit_group_value _ _ _ _ h)).eqTrans (qmul_one_right _ ha))) ha

theorem unit_top (h : Γ ⊢[PRAAx] unitLookup (pool F one L u) B)
    (s : Γ ⊢[PRAAx] stores L o (segment Y X r (pred one))) (hj : Γ ⊢[PRAAx] lt j r)
    (hp : Γ ⊢[PRAAx] lt p X) :
    Γ ⊢[PRAAx] projected (unitColumn F L u B X r o p j) one zero zero one X ≐
      embed (cell Y p j) := by
  refine projected_of_sum h ((unit_sum p h s hj).eqTrans ?_) (embed_canonical _)
  have hit := entry_at (Γ := Γ) Y p j
  exact (GaussianRationalMatrixFiniteSums.sum_delta _ _ _ _ hp).eqTrans
    ((recode_eq _ (GaussianRationalHorner.canonical_congr hit (embed_canonical _))).eqTrans hit)

theorem unit_bottom (h : Γ ⊢[PRAAx] unitLookup (pool F one L u) B)
    (s : Γ ⊢[PRAAx] stores L o (segment Y X r (pred one))) (hj : Γ ⊢[PRAAx] lt j r)
    (hp : Γ ⊢[PRAAx] le X p) :
    Γ ⊢[PRAAx] projected (unitColumn F L u B X r o p j) one zero zero one X ≐ qzero :=
  projected_of_sum h ((unit_sum p h s hj).eqTrans (sum_delta_outside _ _ _ _ hp)) qzero_canonical

#print axioms unit_sum
#print axioms unit_top
#print axioms unit_bottom

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
