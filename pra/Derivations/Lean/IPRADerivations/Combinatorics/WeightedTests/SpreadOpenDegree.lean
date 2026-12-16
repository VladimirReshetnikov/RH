import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenSphere
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenCovolume

/-! # The scalar estimate for a product of local degrees

The degree comparison uses the two weights with their actual
multiplicities. The same factorial series occurs in the dimension
bound and the scalar estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 11100

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (unipotent lifts)
open SpreadNeighborRankWeights.Program (factorials numerator)
open SpreadBesselDegree (product)

open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadBesselFactorials (series)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {b k f ρ p q P Q R : PTm n}

variable {G H w h u : PTm n}

def degreeBound (G H p q b w h u k f ρ : PTm n) :=
  le (H*product k (lifts ρ) b w h u f*pw (cellNum q k ρ) f)
    (G*factorials k f ρ*pw (cellDen p k ρ) f)

ipra_subst degreeBound [SpreadBesselDegree.subst_product,SpreadLinkRatio.subst_lifts,
  SpreadNeighborRankWeights.Program.subst_factorials,subst_cellNum,subst_cellDen]

theorem reduce_degree
    (hk : Γ ⊢[PRAAx] le one k) (hq : Γ ⊢[PRAAx] le one q)
    (hp : Γ ⊢[PRAAx] le p (num 4*q)) (hP : Γ ⊢[PRAAx] le P (R*Q))
    (hb : Γ ⊢[PRAAx] le (pw (num 8*k*R) (num 4)) b)
    (deg : Γ ⊢[PRAAx] degreeBound G H p q b w h u k f ρ) :
    Γ ⊢[PRAAx] reduced G H (rootNum q Q k f ρ) (rootDen p P k f ρ) P Q b w h u k f ρ := by
  have pos : Γ ⊢[PRAAx] le one (cellNum q k ρ) :=
    Common.one_le_mul _ _ (SpreadBesselFactorials.positive _ _) (pw_one_le hq _)
  have scalar := sphere_bound f ρ hk hp hP hb
  unfold degreeBound at deg
  have left := pw_le_pw (num 4)
    (mul_le_mul_right (denProd P Q b k f ρ*rootNum q Q k f ρ) deg)
  have right := mul_le_mul_left (pw (G*factorials k f ρ) (num 4)) scalar
  unfold reduced divisor numerator
  apply Common.mul_cancel_le (pw_one_le (pw_one_le pos f) (num 4))
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) left) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) right

#print axioms reduce_degree

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
