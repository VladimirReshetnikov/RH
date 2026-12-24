import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedParameterSum
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalAffinePermutation
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFubini
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.LiftedResidue
import IPRADerivations.Combinatorics.NewtonBernoulliDistribution
import IPRADerivations.Core.Chain

/-! # Distribution of Newton coefficients after multiplication by a unit

On the lifts of t modulo M, multiplication by v permutes the upper
digits via the affine map with offset ⌊tv/M⌋. This identifies the
rational sum on these lifts with the signed Newton sum. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitDistribution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta beta_congr subst_beta lifts)
open private liftBody from IPRADerivations.Combinatorics.NewtonBernoulliLifts
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply)
open RationalFiniteSum (sum)
open RationalIntegerNormalization (integerCode integerCode_congr subst_integerCode)
open RationalSignedInteger (natCode code_mul normalize_one)
open RationalSignedParameterSum (data subst_data sum_body)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p M v : PTm n}

def value (N e t v : PTm n) := integerCode (beta N (succ e) (rem (t*v) N))
ipra_subst value [subst_integerCode,subst_beta,rem]

private theorem lift_at (N k a M i : PTm n) :
    Γ ⊢[PRAAx] inst2 (RationalSignedParameterSum.body liftBody) i (data N k a M) ≐
      integerCode (beta N k (a + i*M)) := by
  simpa only [liftBody,subst_beta,PTm.subst_add,PTm.subst_mul,Syn.subst_var,Matrix.cons_val] using
    (RationalSignedParameterSum.body_at (Γ := Γ) liftBody N k a M i)

/-- The body and its parameter may come from a larger double sum. -/
theorem distribution_at (f : PTm 2) (e t y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hM : Γ ⊢[PRAAx] le one M)
    (hv : Γ ⊢[PRAAx] gcd v p ≐ one)
    (hf : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift p) ⟶
      inst2 f (var 0) (Syn.shift y) ≐ value (Syn.shift p * Syn.shift M) (Syn.shift e)
        (Syn.shift t + var 0 * Syn.shift M) (Syn.shift v))) :
    Γ ⊢[PRAAx] value (p*M) e (p*t) v ≐ multiply (natCode (pw p e)) (sum f p y) := by
  have pos := le_trans Common.one_le_two hp
  have rows : Γ ⊢[PRAAx] integerCode (lifts (p*M) (succ e) (rem (t*v) M) M p) ≐ sum f p y := by
    refine (sum_body liftBody (p*M) (succ e) (rem (t*v) M) M p).eqSymm.eqTrans
      (RationalAffinePermutation.sum_eq_of_affine _ f p (quo (t*v) M) v _ y hp hv ?_)
    ipra_enter [hj] with [pos,hM] using [subst_data,rem,quo]
    ipra_scope j _ _ shifting [p,M,t,v,e]
    have shifted := LiftedResidue.lifted t' v' j pos hM
    have matchRow := integerCode_congr
      (beta_congr (.eqRefl (p'*M')) (.eqRefl (succ e')) shifted.eqSymm)
    exact (lift_at (p'*M') (succ e') (rem (t'*v') M') M' (rem (quo (t'*v') M' + v'*j) p')).eqTrans
      (matchRow.eqTrans (hf.allOpen.wk.impE hj).eqSymm)
  exact ipra_chain [
    integerCode_congr (beta_congr (.eqRefl (p*M)) (.eqRefl (succ e)) (LiftedResidue.scaled p M t v)),
    integerCode_congr (Combinatorics.NewtonBernoulli.distribution M e (rem (t*v) M) pos),
    ← code_mul (ZT.ofNat (pw p e)) (lifts (p*M) (succ e) (rem (t*v) M) M p),
    multiply_congr (normalize_one _).eqSymm rows]

def params (N e t M : PTm n) := data N e t M
ipra_subst params [subst_data]

/-- Row v, column j, and the four shared parameters. -/
def table : PTm 3 :=
  let z : PTm 3 := var 2
  value (fstT (fstT z)) (sndT (fstT z)) (fstT (sndT z) + var 1 * sndT (sndT z)) (var 0)

theorem table_at (N e t M v j : PTm n) :
    Γ ⊢[PRAAx] inst3 table v j (params N e t M) ≐ value N e (t+j*M) v := by
  ipra_eval [table,params,data,subst_value]

abbrev body := GaussianRationalFubini.rowBody table

theorem body_at (N e t M v j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (pairT v (params N e t M)) ≐ value N e (t+j*M) v :=
  (GaussianRationalFubini.row_entry table v j _).eqTrans (table_at N e t M v j)

theorem distribution (e t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hM : Γ ⊢[PRAAx] le one M) (hv : Γ ⊢[PRAAx] gcd v (p*M) ≐ one) :
    Γ ⊢[PRAAx] value (p*M) e (p*t) v ≐
      multiply (natCode (pw p e)) (sum body p (pairT v (params (p*M) e t M))) := by
  have unit := Gcd.coprime_divisors hv (dvd_refl v) (dvd_of_multiple (.eqRefl (p*M)))
  refine distribution_at body e t _ hp hM unit ?_
  ipra_enter [_hj] using [subst_pairT,subst_params]
  rw [← GaussianRationalFubini.row_body_at]
  exact body_at _ _ _ _ _ _

#print axioms distribution_at
#print axioms table_at
#print axioms body_at
#print axioms distribution

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitDistribution
