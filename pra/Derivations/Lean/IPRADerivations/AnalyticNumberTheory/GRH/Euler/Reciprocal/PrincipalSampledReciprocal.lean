import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.GaussianMobiusReciprocal
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.ReciprocalDivisorClock

/-! Finite Möbius inversion for the actual rounded principal Dirichlet
samples. At rational real part `a/b`, each signed coefficient has error at
most `632(m+1)/2^p` at a clock computed from the divisor pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSampledReciprocal

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd' dvd_le')
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint)
open PrincipalRightUnitArithmetic (unitDirichletRow subst_unitDirichletRow unit_dirichlet_row_product)
open ReciprocalDivisorClock (indexed indexed_at clock subst_clock row_paid)
open GaussianMobiusReciprocal (productsClose convolution coefficient_estimate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def program : PTm 9 :=
  unitDirichletRow (var 1) (var 2) (var 3) (var 0) (var 4) (var 5) (var 6) (var 7) (var 8)

def row : PTm 2 := indexed program

def data (q K p a b tp tn den : PTm n) : PTm n := pack ![q,K,p,a,b,tp,tn,den]

ipra_subst data [subst_pack]

theorem row_at (q K p a b tp tn den d : PTm n) :
    Γ ⊢[PRAAx] inst2 row d (data q K p a b tp tn den) ≐ unitDirichletRow q K p d a b tp tn den := by
  have e := indexed_at (Γ := Γ) program d ![q,K,p,a,b,tp,tn,den]
  have args : (Fin.cases d ![q,K,p,a,b,tp,tn,den] : Fin 9 → PTm n) = ![d,q,K,p,a,b,tp,tn,den] := by
    funext i; fin_cases i <;> rfl
  rw [args] at e
  simpa [row,data,program,subst_unitDirichletRow,Syn.subst_var,Fin.cases_zero,Fin.cases_succ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ] using e

/-- All divisor products are paid at any clock above the computed one. -/
theorem products_close (q K p a b tp tn den m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hm : Γ ⊢[PRAAx] le one m) (hK : Γ ⊢[PRAAx] le (clock p m a b tp tn den) K) :
    Γ ⊢[PRAAx] productsClose row (data q K p a b tp tn den) m (succ m) (num 316) (unit p) := by
  refine .allI (.impI (.impI ?_))
  let sh (u : PTm n) := Syn.shift u
  let d : PTm (n+1) := var 0
  let M := sh m
  let div := (d ≐ succ (pred d)) ⋏ (rem M d ≐ zero)
  let Δ := div :: lt d (succ M) :: Γ.map Fm.shift
  have hf : Δ ⊢[PRAAx] div := Prf.hyp0
  have di := hf.andE₁
  have qr := hf.andE₂
  have pos := Common.one_le_of_pos di
  have mp := Common.pos_of_one_le ((Order.shift_one_le hm).wk.wk : Δ ⊢[PRAAx] le one M)
  have cp := BlockCross.one_le_quo pos (dvd_le' di qr mp)
  have fact := (eq_of_dvd' di qr).eqSymm
  have budget := row_paid (sh p) M (sh a) (sh b) (sh tp) (sh tn) (sh den) d (Prf.hyp1 : Δ ⊢[PRAAx] _)
  have up : Δ ⊢[PRAAx] le (clock (sh p) M (sh a) (sh b) (sh tp) (sh tn) (sh den)) (sh K) := by
    simpa only [M,sh,Fm.shift,Syn.shift,subst_le,subst_clock] using hK.shift.wk.wk
  let R (v : PTm (n+1)) := unitDirichletRow (sh q) (sh K) (sh p) v (sh a) (sh b) (sh tp) (sh tn) (sh den)
  have near := unit_dirichlet_row_product (sh q) (sh K) (sh p) d (quo M d) (sh a) (sh b) (sh tp) (sh tn) (sh den)
    (Order.shift_one_le hq).wk.wk pos cp (Order.shift_one_le hb).wk.wk (Order.shift_one_le hd).wk.wk
    (le_trans budget up)
  have actual : Δ ⊢[PRAAx] R (d*quo M d) ≐ R M := by
    ipra_congr (unitDirichletRow (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
      with [.eqRefl _,.eqRefl _,.eqRefl _,fact,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _,.eqRefl _]
  have hread (v : PTm (n+1)) : Δ ⊢[PRAAx] inst2 row v
      (data (sh q) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den)) ≐ R v := row_at _ _ _ _ _ _ _ _ v
  simpa only [Δ,div,M,d,sh,Syn.shift,subst_data,subst_unit,PTm.subst_num,PTm.subst_succ] using
    distance_congr (qmul_congr (hread d).eqSymm (hread (quo M d)).eqSymm) (actual.eqTrans (hread M).eqSymm)
      (.eqRefl _) (.eqRefl _) near

/-- Coefficient at the literal divisor clock. The two finite sums use the
same retained row at every divisor and complementary divisor. -/
theorem at_computed_clock (q p a b tp tn den B m : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one den)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le (succ m) B) :
    let K := clock p m a b tp tn den
    let x := data q K p a b tp tn den
    Γ ⊢[PRAAx] distanceBounded (convolution true row x B m (succ m))
      (qadd (convolution false row x B m (succ m))
        (qmul (unitDirichletRow q K p m a b tp tn den) (radiusPoint (eqb m one) one)))
      (succ m * num 632) (unit p) := by
  let K := clock p m a b tp tn den
  let x := data q K p a b tp tn den
  have near := coefficient_estimate row x B m (succ m) (num 316) (unit p)
    hm hB (le_refl _) (unit_positive p) (products_close q K p a b tp tn den m hq hb hd hm (le_refl _))
  have size : Γ ⊢[PRAAx] succ m*num 316+succ m*num 316 ≐ succ m*num 632 := by ipra_ring
  exact distance_congr (.eqRefl _) (qadd_congr (.eqRefl _) (qmul_congr (row_at q K p a b tp tn den m)
    (.eqRefl _))) size (.eqRefl _) near

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalSampledReciprocal
