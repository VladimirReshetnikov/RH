import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicTowerSubstitution

/-! Bézout coefficients for the running product of the substituted proper factors. The second input of each pair is Φ_j(X^r). -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qadd qmul evaluate)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMonicReduction (evaluate_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPowerAlgebra (power_composition)
open CyclotomicFactorPrimeExact (binomial_value)
open CoprimeStagesLists (mul plus nil unit mul_value plus_value nil_value unit_value subst_nil subst_unit)
open CoprimeStagesProducts (phi gauss gauss_zero gauss_skip gauss_take gauss_keep binomial_split)
open CoprimeStagesPairwise (binomial_coprime binomial_congr pairA pairBeta)
open TerminalVacuumCyclotomicExactness (exact_through)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
open CyclotomicTowerSubstitution (compose compose_value)
open CoprimeStagesLists (bezout_product bezout_cofactor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (d r j : PTm n) := compose (gauss d j) r

def partner (d r j : PTm n) := mul (multiplier d r j) (product j r j)

ipra_subst product
ipra_subst partner

theorem partner_law (d r j z : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (hj : Γ ⊢[PRAAx] le one j) (hlt : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] qadd (qmul (evaluate (coefficient d r j) z) (evaluate (phi (r*d)) z))
      (qmul (evaluate (partner d r j) z) (evaluate (phi j) (power z r))) ≐ qone := by
  refine Prf.eqTrans ?_ (pair d r j z hr hj hlt)
  unfold partner product
  ipra_gauss_eq with [mul_value (multiplier d r j) (compose (gauss j j) r) z,
    compose_value (gauss j j) r z hr]

def step (d r j S : PTm n) : PTm n :=
  let a := plus (fstT S) (mul (mul (sndT S) (product d r j)) (coefficient d r j))
  let b := mul (sndT S) (partner d r j)
  RationalArithmetic.select (Signum.sg j) S
    (RationalArithmetic.select (Signum.sg (rem d j)) (pairT a b) S)

ipra_subst step [Signum.sg]

def stepF : PR 4 := PTm.toPR (step (var 0) (var 1) (var 2) (var 3))
def start : PTm 1 := pairT nil unit
def body : PTm 3 := app stepF ![fstT (var 2),sndT (var 2),var 0,var 1]
def foldF : PR 2 := rec2 start body
def coeffs (d r j : PTm n) := ap2 foldF j (pairT d r)

ipra_subst coeffs

theorem initial (d r : PTm n) : Γ ⊢[PRAAx] coeffs d r zero ≐ pairT nil unit := by
  simpa only [coeffs,foldF,start,subst_pairT,subst_nil,subst_unit] using
    rec2_zero (Γ := Γ) start body (pairT d r)

theorem next (d r j : PTm n) :
    Γ ⊢[PRAAx] coeffs d r (succ j) ≐ step d r j (coeffs d r j) := by
  have program (a b c S : PTm n) : Γ ⊢[PRAAx] app stepF ![a,b,c,S] ≐ step a b c S := by
    simpa [stepF] using toPR_eq (Γ := Γ) (step (var 0) (var 1) (var 2) (var 3) : PTm 4) ![a,b,c,S]
  refine (rec2_succ_app start stepF ![fstT (var 2),sndT (var 2),var 0,var 1] j (pairT d r) _
    (by funext i; fin_cases i <;> simp; rfl)).eqTrans
    ((program (fstT (pairT d r)) (sndT (pairT d r)) j (coeffs d r j)).eqTrans ?_)
  ipra_congr (step (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [fst_pair d r,snd_pair d r,Prf.eqRefl j,Prf.eqRefl (coeffs d r j)]

#print axioms partner_law
#print axioms initial
#print axioms next

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicTower
