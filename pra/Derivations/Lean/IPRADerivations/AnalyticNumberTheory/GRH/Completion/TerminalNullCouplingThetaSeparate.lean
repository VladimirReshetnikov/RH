import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPiece

/-! Extract the integral correction from any one binomial term without increasing the clearing power. -/

set_option autoImplicit false
set_option maxHeartbeats 1920000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open TerminalJetExponential (divisor subst_divisor factorialCost subst_factorialCost
  scales rootExponent subst_rootExponent)
open HeckeColengthResidueAlgebra (packed_vectors_eq_of_entries)
open HeckeColengthResidueSums (scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueScalar (scalar_vector_multiply)
open HeckeColengthMonicResidueRepack (monic_raw_residue_tensor_assoc)
open HeckeColengthResidueAlgebra (product_congr)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mul_pair_congr (q F R S : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] monicMul q F R S a b ≐ monicMul q F R S a' b' :=
  product_congr _ _ _ ha hb

theorem separate (p k F R S X U D I C d i j A B : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hs : Γ ⊢[PRAAx] scales p D I C)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (root : Γ ⊢[PRAAx] monicPower (pw p k) F R S X D ≐ scalarVector (pw p k) F p U)
    (h : Γ ⊢[PRAAx] le ((i+j)+(i+j)) d) :
    let q := pw p k
    let mul := monicMul q F R S
    let Y := monicPower q F R S X (I*j)
    Γ ⊢[PRAAx] piece p k F R S X d (i+j)
        (scalarVector q F (binom (i+j) i) (mul A (mul Y B))) ≐
      mul (piece p k F R S X d i A) (errorPiece p k F R S X U C j B) := by
  intro q mul Y
  have pos := le_trans Common.one_le_two hq
  let T := mul (monicPower q F R S X ((p+one)*i)) A
  let Z := mul (paidPower q F R S X U p C j) B
  have factor := (mul_pair_congr q F R S
      (correction_power q F R S X U p D I C j hp hs hq hF hR root) (.eqRefl B)).eqTrans
    (monic_scalar_left q F R S _ _ _ pos)
  have pull := (mul_pair_congr q F R S (.eqRefl T) factor).eqTrans
    (monic_scalar_right q F R S _ _ _ pos hF)
  refine (piece_pair p k F R S X d I i j A B hq hF hR).eqTrans ?_
  refine (scalar_right_congr _ _ _ ((scalar_right_congr _ _ _ pull).eqTrans
    (scalar_vector_multiply _ _ _ _ _ pos))).eqTrans ?_
  refine (scalar_product_congr _ _ _ _ _ _ _ pos (bin_weight p k d i j hp h)).eqTrans ?_
  exact (scalar_mul_pair q F R S (weight p k d i) (weight p k (factorialCost p j) j) T Z pos hF).eqSymm.eqTrans
    (mul_pair_congr q F R S (.eqRefl _) (monic_scalar_left q F R S _ _ _ pos).eqSymm)

#print axioms mul_pair_congr
#print axioms separate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
