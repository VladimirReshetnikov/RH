import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryParity

/-! A primitive candidate at an odd prime has odd norm. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_quotients gauss eq_of_dvd' dvd_of_eq'
  dvd_mul' dvd_sub' dvd_self' gcd_dvd' coprime_dvd_left coprime_mul gcd_comm_one eq_one_of_coprime_dvd
  pos_of_eq_mul square_of_coprime dvd_le')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_add' dvd_trans')
open Denominator (strip_prime)

theorem parity_agree (f : Γ ⊢[PRAAx] par (norm x y) ≐ zero) :
    Γ ⊢[PRAAx] par x ≐ par y := by
  have z : Γ ⊢[PRAAx] par (num 9239) ≐ one :=
    (congrAp1 parF (show Γ ⊢[PRAAx] num 9239 ≐ two*num 4619 + one by ipra_ring)).eqTrans (par_double_succ _)
  unfold norm at f
  exact (par_sq _).eqSymm.eqTrans ((par_eq_of_add_even f).eqTrans
    ((par_mul_odd _ z).eqTrans (par_sq _)))

theorem primitive_even (g : Γ ⊢[PRAAx] gcd y x ≐ one)
    (e : Γ ⊢[PRAAx] par x ≐ zero) (f : Γ ⊢[PRAAx] par y ≐ zero) : Γ ⊢[PRAAx] Fm.bot := by
  have p := Common.succ_pos (Γ := Γ) (one : PTm n)
  have a := coprime_dvd_left p (dvd_of_eq' p (even_of f)) g
  have b := eq_one_of_coprime_dvd p a (dvd_of_eq' p (even_of e))
  exact lt_irrefl one _ (lt_congr (.eqRefl _) b (le_refl _))

theorem candidate_odd (o : Γ ⊢[PRAAx] par q ≐ one) (h : Γ ⊢[PRAAx] candidate q x y) :
    Γ ⊢[PRAAx] par (norm x y) ≐ one := by
  have z := h.andE₂.andE₂
  have d := eq_of_dvd' (norm_positive x z.andE₁) z.andE₂.andE₂
  ipra_cases (par_cases (norm x y)) as [f,a] with [o,d,z]
  · have v := parity_agree f
    ipra_cases (par_cases x) as [r,s] with [o,d,z,v]
    · exact .botE _ (primitive_even z.andE₂.andE₁ r (v.eqSymm.eqTrans r))
    have w := odd_pair s (v.eqSymm.eqTrans s)
    have g := d.eqTrans (congrMul w (.eqRefl _))
    have e : (par x ≐ one) :: (par (norm x y) ≐ zero) :: Γ ⊢[PRAAx] q*q ≐
        two*((eighth x + num 9239*eighth y + num 1155)*quo (num 4*(q*q)) (norm x y)) :=
      Common.mul_cancel_eq (show _ ⊢[PRAAx] num 4 ≐ succ (pred (num 4)) from Common.succ_pos _)
        (g.eqTrans (by ipra_ring))
    exact .botE _ (succ_ne_zero (((par_sq _).eqTrans o).eqSymm.eqTrans
      ((congrAp1 parF e).eqTrans (par_double _))))
  · exact a

#print axioms parity_agree
#print axioms primitive_even
#print axioms candidate_odd

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
