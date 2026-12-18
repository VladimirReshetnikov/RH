import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGreedyClearing
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyRate
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyImages
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyIndependentBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyPoolSelection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedyWidthBudget
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSingleOrbitSum

/-! # Select from a tested pool that spans the projected comparison map

The pool Y of width k can be redundant and can use a different normalization
from A. The factorization Y C = P A Q enters only the rank argument.
The length and local clearing hypotheses concern the actual translates
of Y. The translate count is charged at the original source dimension s.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (metricGram matTrace)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMetricTraceInequalities (orthProjector)
open RationalProjectedEnergy (gramOp nearIdentity retainedEnergy projected_rate
  singleBound second_of_single leftAction preserves)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody greedyBasis greedyRank)
open RationalLocalClearing (localBudget clearCost greedy_cost)
open RationalDivision (rationalEq_of_eq)
open RootFreeGreedyRank (greedyStepCount199 logEnough199)
open GeometricSequenceDecay (one_le_rank)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (U p q : PTm 2) (G H P Q A Y C N m s k v a b K y w l d ℓ J R L α β : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (pr : Γ ⊢[PRAAx] orthProjector G P m) (hq : Γ ⊢[PRAAx] orthProjector H Q s)
    (tr : Γ ⊢[PRAAx] matTrace P m ≐ natCode v)
    (hN : Γ ⊢[PRAAx] le one N) (iso : Γ ⊢[PRAAx] isometries U G N m y)
    (comm : Γ ⊢[PRAAx] preserves U P N m y)
    (action : Γ ⊢[PRAAx] leftAction U p q N m y w)
    (hb : Γ ⊢[PRAAx] le (num 1000) b) (width : Γ ⊢[PRAAx] le one s)
    (size : Γ ⊢[PRAAx] le a s)
    (loss : Γ ⊢[PRAAx] le (monus (pw b (num 8)) one * s) (pw b (num 8) * a))
    (hk : Γ ⊢[PRAAx] le one K) (room : Γ ⊢[PRAAx] le (K+one) (pw b two))
    (hd : Γ ⊢[PRAAx] le one d) (log : Γ ⊢[PRAAx] logEnough199 (K+one) l d)
    (near : Γ ⊢[PRAAx] nearIdentity (gramOp G H A m s) s b)
    (first : Γ ⊢[PRAAx] retainedEnergy G H (matMul P (matMul A Q m s s) m m s) m s a b)
    (second : Γ ⊢[PRAAx] singleBound U G H A N m s v b y)
    (sub : Γ ⊢[PRAAx] inside U P Y N m k y)
    (factor : Γ ⊢[PRAAx] matEq (matMul Y C m k s) (matMul P (matMul A Q m s s) m m s) m s)

include gs gp hs hp pr hq tr hN iso comm action hb width size loss hk room hd log near first second
  sub factor

/-- The selected rank and number of translates use only the factorization
and the moments. Neither column lengths nor local clearing enter here. -/
theorem pool_rank :
    let z := greedy199Param G zero Y m k y
    let j := greedyStepCount199 v a l d
    let r := greedyRank (translateBlockBody U) G N m k z j
    let B := greedyBasis (translateBlockBody U) G N m k z j
    Γ ⊢[PRAAx] le (K*v) ((K+one)*r) ⋏ le (j*s*d) (num 3*v*l) ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r := by
  intro z j r B
  have big : Γ ⊢[PRAAx] le two (pw b (num 8)) :=
    le_trans (le_trans (by ipra_le!) hb) (le_base_pw (by ipra_le!))
  have pos := Common.one_le_monus_of_lt one _ big
  have split := (eq_add_of_le (le_trans Common.one_le_two big)).eqTrans (add_comm _ _)
  have frac := le_congr (.eqRefl _) (congrMul split (.eqRefl a)) loss
  have bill := original_budget _ s a v l d pos width hd frac
  have rate := projected_rate gs gp hs hp pr hq tr hb (original_width _ s a pos frac) near first
  have hv := one_le_rank _ _ _ _ (by ipra_le!) bill.andE₁ rate
  have sel := pool_selection U G H P Q A Y C N m s k v a b (K+one) y l d gs gp hs hp pr hq
    (rationalEq_of_eq tr) hN iso comm hb hv bill.andE₁ size loss (le_add_left one K) room near
    first (second_of_single gs gp hs hp hN iso action second) sub factor hd rate log
  have reached := le_congr (congrMul (add_monus K one) (.eqRefl v)) (.eqRefl _) sel.andE₁
  have basis := translated_basis_with U G zero P Y N m k v y j gs gp pr tr hN sub
  exact .andI reached (.andI bill.andE₂ (.andI (one_le_rank _ _ _ _ hk hv reached) basis))

theorem pool_direct
    (primeℓ : Γ ⊢[PRAAx] prime ℓ)
    (caps : Γ ⊢[PRAAx] imageCaps (translateBlockBody U) J R L N m k (greedy199Param G zero Y m k y) α)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) ℓ R L N m k (greedy199Param G zero Y m k y) β) :
    let z := greedy199Param G zero Y m k y
    let j := greedyStepCount199 v a l d
    let r := greedyRank (translateBlockBody U) G N m k z j
    let B := greedyBasis (translateBlockBody U) G N m k z j
    let W := matMul R B L m r
    Γ ⊢[PRAAx] le (K*v) ((K+one)*r) ⋏ le (j*s*d) (num 3*v*l) ⋏
      le one r ⋏ le r v ⋏ positivePivots (metricGram G B m r) r ⋏ matEq (matMul P B m m r) B m r ⋏
      columnCap J W L r α ⋏ le (clearCost ℓ W L r) (j*β) := by
  intro z j r B W
  have sel := pool_rank U p q G H P Q A Y C N m s k v a b K y w l d
    gs gp hs hp pr hq tr hN iso comm action hb width size loss hk room hd log near first second sub factor
  have cap := greedy_cap _ _ _ _ _ _ _ _ _ _ j gs gp hN caps
  have localCost := greedy_cost _ _ _ _ _ _ _ _ _ _ j primeℓ gs gp hN cost
  ipra_rcases sel as ⟨reach,count,pos,dim,piv,fix⟩
  exact .andI reach (.andI count (.andI pos
    (.andI dim (.andI piv (.andI fix (.andI cap.andE₂ localCost.andE₂))))))

#print axioms pool_rank
#print axioms pool_direct

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
