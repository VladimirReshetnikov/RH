import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalWeightedFubini
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitDistribution
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ResidueSum

/-! # Distribution of a Newton kernel with weights supported on units

Each active row is a distribution identity for one unit v. The remaining
rows have zero weight. Interchanging the two finite sums recovers the
same weighted kernel at the lifted arguments. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonWeightedKernel

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta_congr)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_eq_zero_right rationalEq_of_eq)
open RationalFiniteFubini (row column)
open RationalFiniteSum (sum subst_sum sum_well_formed)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalIntegerNormalization (integerCode_congr)
open RationalNormalForm (wellFormed)
open RationalSignedInteger (natCode)
open RationalWeightedFubini (weighted column_of_terms exchange)
open NewtonUnitDistribution (value subst_value table params subst_params table_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x v p M : PTm n}

/-- Only the entries below the modulus are used. -/
def supported (f : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ neg (gcd (var 0) (Syn.shift N) ≐ one) ⟶
    inst2 f (var 0) (Syn.shift x) ≐ scalarZero)
ipra_subst supported [Syn.subst_shift,Syn.shift_subst,↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]

theorem supported_at (hs : Γ ⊢[PRAAx] supported f N x)
    (hv : Γ ⊢[PRAAx] lt v N) (hn : Γ ⊢[PRAAx] neg (gcd v N ≐ one)) :
    Γ ⊢[PRAAx] inst2 f v x ≐ scalarZero := by
  ipra_elim hs at v with [hv,hn] using [supported,↓Gcd.subst_gcd,subst_inst2,subst_scalarZero]

def data (N e x : PTm n) := pairT (pairT N e) x
ipra_subst data

def summand (f : PTm 2) : PTm 2 :=
  let d : PTm 2 := sndT (var 1)
  multiply (value (fstT (fstT d)) (sndT (fstT d)) (fstT (var 1)) (var 0))
    (inst2 f (var 0) (sndT d))

theorem summand_at (f : PTm 2) (N e t x v : PTm n) :
    Γ ⊢[PRAAx] inst2 (summand f) v (pairT t (data N e x)) ≐
      multiply (value N e t v) (inst2 f v x) := by
  ipra_eval [summand,data,subst_multiply,subst_value,subst_inst2]
  exact multiply_congr (.eqRefl _) (congrInst2 f (.eqRefl v) (snd_pair t (pairT (pairT N e) x)).sndE)

def kernel (f : PTm 2) (N e t x : PTm n) := sum (summand f) N (pairT t (data N e x))
ipra_subst kernel [subst_sum,subst_data]

def program (f : PTm 2) : PTm 2 :=
  sum (summand f) (fstT (fstT (var 1))) (pairT (var 0) (var 1))

theorem program_at (f : PTm 2) (N e t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (program f) t (data N e x) ≐ kernel f N e t x := by
  simp only [program,inst2,subst_sum,subst_pairT,subst_fstT,Syn.subst_var,Matrix.cons_val]
  exact RationalSumSegments.sum_congr _ (fst_pair (pairT N e) x).fstE (.eqRefl _)

theorem program_well_formed (f : PTm 2) (t y : PTm n) :
    Γ ⊢[PRAAx] wellFormed (inst2 (program f) t y) := by
  simp only [program,inst2,subst_sum]
  exact sum_well_formed _ _ _

theorem value_mod (N e t v : PTm n) :
    Γ ⊢[PRAAx] value N e (rem t N) v ≐ value N e t v := by
  have r := Division.rem_rem_of_factor (Γ := Γ) (x := t) (Common.mul_one_right N).eqSymm
  exact integerCode_congr (beta_congr (.eqRefl N) (.eqRefl (succ e))
    (Division.rem_mul_congr_all r (.eqRefl (rem v N))))

theorem orbit_at (f : PTm 2) (N e t x : PTm n) :
    Γ ⊢[PRAAx] ExpandingResidueOrbit.value (program f) N (data N e x) t ≐ kernel f N e t x := by
  refine (program_at f N e (rem t N) x).eqTrans (RationalKernel.sum_eq _ _ _ _ _ ?_)
  ipra_enter [_hv] using [subst_pairT,subst_data,rem]
  ipra_scope i _ _ shifting [N,e,t,x]
  exact ipra_chain [summand_at f N' e' (rem t' N') x' i,
    multiply_congr (value_mod N' e' t' i) (.eqRefl _), ← summand_at f N' e' t' x' i]

private theorem scaled_row (e t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hM : Γ ⊢[PRAAx] le one M) (hs : Γ ⊢[PRAAx] supported f (p*M) x)
    (hv : Γ ⊢[PRAAx] lt v (p*M)) :
    Γ ⊢[PRAAx] inst2 (summand f) v (pairT (p*t) (data (p*M) e x)) ≐
      multiply (multiply (natCode (pw p e)) (row table v p (params (p*M) e t M))) (inst2 f v x) := by
  refine (summand_at f _ _ _ _ _).eqTrans ?_
  ipra_rcases eq_or_ne (gcd v (p*M)) one as hu | hn with [hp,hM,hs,hv]
  · exact multiply_congr (NewtonUnitDistribution.distribution e t hp hM hu) (.eqRefl _)
  · have z := rationalEq_of_eq (supported_at hs hv hn)
    exact (multiply_eq_zero_right z).eqTrans (multiply_eq_zero_right z).eqSymm

theorem column_at (f : PTm 2) (N e t M x j : PTm n) :
    Γ ⊢[PRAAx] column (weighted table f) j N (pairT (params N e t M) x) ≐
      kernel f N e (t+j*M) x := by
  refine column_of_terms _ _ _ _ _ _ _ _ ?_
  ipra_enter [_hv] using [subst_inst3,subst_inst2,subst_params,subst_pairT,subst_data]
  ipra_scope i _ _ shifting [N,e,t,M,x,j]
  exact (multiply_congr (table_at N' e' t' M' i j') (.eqRefl _)).eqTrans
    (summand_at f N' e' (t'+j'*M') x' i).eqSymm

theorem distribution (e t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hM : Γ ⊢[PRAAx] le one M) (hs : Γ ⊢[PRAAx] supported f (p*M) x) :
    Γ ⊢[PRAAx] kernel f (p*M) e (p*t) x ≐ multiply (natCode (pw p e))
      (ResidueSum.sum (program f) (p*M) (data (p*M) e x) t M p) := by
  refine exchange table f (summand f) (ResidueSum.body (program f)) (p*M) p
    (params (p*M) e t M) x (pairT (p*t) (data (p*M) e x))
    (ResidueSum.pack (p*M) (data (p*M) e x) t M) (natCode (pw p e)) ?_ ?_
  · ipra_enter [hv] with [hp,hM,hs] using [subst_pairT,subst_data,subst_params,subst_supported,
      RationalSignedInteger.subst_natCode,pw,subst_inst2]
    exact scaled_row (Syn.shift e) (Syn.shift t) hp hM hs hv
  · ipra_enter [_hj] using [subst_pairT,subst_data,subst_params,ResidueSum.subst_pack]
    ipra_scope j _ _ shifting [p,M,e,t,x]
    exact ipra_chain [column_at f (p'*M') e' t' M' x' j,
      ← orbit_at f (p'*M') e' (t'+j*M') x',
      ← ResidueSum.body_at (program f) (p'*M') (data (p'*M') e' x') t' M' j]

theorem orbit_distribution (e t : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hM : Γ ⊢[PRAAx] le one M) (hs : Γ ⊢[PRAAx] supported f (p*M) x) :
    Γ ⊢[PRAAx] ExpandingResidueOrbit.value (program f) (p*M) (data (p*M) e x) (p*t) ≐
      multiply (natCode (pw p e)) (ResidueSum.sum (program f) (p*M) (data (p*M) e x) t M p) :=
  (orbit_at f _ _ _ _).eqTrans (distribution e t hp hM hs)

#print axioms supported_at
#print axioms summand_at
#print axioms program_at
#print axioms program_well_formed
#print axioms value_mod
#print axioms orbit_at
#print axioms column_at
#print axioms distribution
#print axioms orbit_distribution

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonWeightedKernel
