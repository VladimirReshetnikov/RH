import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSide
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalSourceProjectedCoordinates

/-! The selected entries at a generator label use one restricted chain
for each translate. Read all of them, and the scaled group coefficient,
before the final projection and filling. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedEvaluator

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (select_one)
open TerminalGeneratorCoordinate (term_at projected)
open TerminalGeneratorProjection (target)
open TerminalGeneratorReference (referenceClasses at_reference)
open TerminalThetaPolynomial (group)
open TerminalSourceShortNorm (classRows)
open TerminalFillingValueRows (valueRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 :=
  let d := var 2
  TerminalGeneratorTranslate.sum (fstT d) (fstT (sndT d)) (fstT (sndT (sndT d)))
    (var 1) (var 0) (sndT (sndT (sndT d)))

def chains (U m i N G X : PTm n) :=
  table body N G (pairT U (pairT m (pairT i X)))

def coeffBody : PTm 3 :=
  let d := var 2
  target (cell (group (fstT d)) (var 0) zero) (fstT (sndT d)) (sndT (sndT d))

def coeff (U m i G : PTm n) := table coeffBody G one (pairT U (pairT m i))

def column (U m i N G X : PTm n) := rightMap (chains U m i N G X) (coeff U m i G) N G one

ipra_subst chains
ipra_subst coeff
ipra_subst column

theorem chain_at (U m i N G X y t : PTm n) (hy : Γ ⊢[PRAAx] lt y N) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] cell (chains U m i N G X) y t ≐ TerminalGeneratorTranslate.sum U m i t y X := by
  refine (table_lookup body N G (pairT U (pairT m (pairT i X))) y t hy ht).eqTrans ?_
  ipra_eval [body]

theorem coeff_at (U m i G t : PTm n) (ht : Γ ⊢[PRAAx] lt t G) :
    Γ ⊢[PRAAx] cell (coeff U m i G) t zero ≐ target (cell (group U) t zero) m i := by
  refine (table_lookup coeffBody G one (pairT U (pairT m i)) t zero ht (le_refl one)).eqTrans ?_
  ipra_eval [coeffBody]

theorem projected_at (U m i N G X y : PTm n) (hy : Γ ⊢[PRAAx] lt y N) :
    Γ ⊢[PRAAx] projected U m i y G X ≐ cell (column U m i N G X) y zero := by
  refine Prf.eqTrans ?_ (right_map_cell _ _ N G one y zero hy (le_refl one)).eqSymm
  unfold projected scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [ht] with [hy]
  ipra_scope t sh Δ shifting [U,m,i,N,G,X,y]
  exact (term_at U' m' i' y' X' t).eqTrans
    ((qmul_congr (chain_at U' m' i' N' G' X' y' t hy ht).eqSymm
      (coeff_at U' m' i' G' t ht).eqSymm).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem selected_at (P m i c N k G X r p y j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hy : Γ ⊢[PRAAx] lt y N)
    (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (entry (referenceClasses P m i c N k G X r) p) y j ≐
      cell (column (cell P p j) m i N G X) y zero :=
  (at_reference _ _ _ _ _ _ _ _ _ _ _ _ hp hy (le_trans hj hr)).eqTrans
    ((select_one _ _ _ (Common.sg_of_one_le (Common.one_le_monus_of_lt j r hj))).eqTrans
      (projected_at _ _ _ _ _ _ _ hy))

theorem filled_at (F P m i c b N k G X r p u j : PTm n)
    (hp : Γ ⊢[PRAAx] lt p c) (hu : Γ ⊢[PRAAx] lt u b)
    (hr : Γ ⊢[PRAAx] le r k) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (classRows F (referenceClasses P m i c N k G X r) b N k p) u j ≐
      cell (valueRows F (column (cell P p j) m i N G X) b N one) u zero := by
  refine (right_map_cell F _ b N k u j hu (le_trans hj hr)).eqTrans
    (Prf.eqTrans ?_ (right_map_cell F _ b N one u zero hu (le_refl one)).eqSymm)
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hy] with [hp,hr,hj]
  ipra_scope y sh Δ shifting [P,m,i,c,N,k,G,X,r,p,j]
  have e := selected_at P' m' i' c' N' k' G' X' r' p' y j' hp hy hr hj
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) e).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms projected_at
#print axioms filled_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRestrictedEvaluator
