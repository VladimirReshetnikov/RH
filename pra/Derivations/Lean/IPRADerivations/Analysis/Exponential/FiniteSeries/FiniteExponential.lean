import IPRADerivations.Analysis.Exponential.Polynomials.LogarithmExponentialCoefficients
import IPRADerivations.Core.SumTactics
import IPRADerivations.Core.OrderTactics

/-!
# Literal finite exponential polynomials and their differential residual

Finite algebra for Gamma (C4). `exponential x D N` is the actually evaluated
polynomial `N! D^N ∑_{k≤N} (x/D)^k/k!`. Its coefficients are computed from
binomial coefficients and factorials, and their exact denominator-clearing
identity is derived. `derivative` evaluates the literal termwise formal
derivative, independently of `exponential`.

All cutoffs and signed input coordinates are internal. The exact polynomial
identity `D E'_N = E_N - x^N` is proved from the two literal sums. No recurrence
or derivative identity is a premise. The coefficient/Bell identification,
complex evaluation, analytic tails and the completed C4 name identity remain
separate obligations.
-/

set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.FiniteExponential

open_ipra
open LeanProofs.IPRA.Analysis.LogarithmExponentialCoefficients (value code eval_value_code eval_value_congr monus_succ_le)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open LeanProofs.IPRA.Combinatorics.Binomial (binom pos_mul quo_of_eq)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq mul_cancel)
open LeanProofs.IPRA.Probability.Independence (sum_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ## Actual signed powers -/

def powerStep : PTm 3 := code (value (var 1)*value (var 2))
def powerF : PR 2 := rec2 (pairT one zero) powerStep
def powerCode (x k : PTm n) : PTm n := ap2 powerF k x
def power (x k : PTm n) : ZT n := value (powerCode x k)

ipra_subst powerCode
ipra_subst power

theorem powerCode_zero (x : PTm n) : Γ ⊢[PRAAx] powerCode x zero ≐ pairT one zero := by
  simpa [powerCode,powerF] using rec2_zero (Γ := Γ) (pairT one zero) powerStep x

theorem powerCode_succ (x k : PTm n) :
    Γ ⊢[PRAAx] powerCode x (succ k) ≐ code (power x k*value x) := by
  simpa [powerCode,powerF,powerStep,power] using rec2_succ (Γ := Γ) (pairT one zero) powerStep k x

theorem power_zero (x : PTm n) : Γ ⊢[PRAAx] ZT.eq (power x zero) (ZT.natLit 1) := by
  apply ZT.derive
  exact (eval_value_congr (powerCode_zero x)).trans (eval_value_code (ZT.natLit 1))

theorem power_succ (x k : PTm n) : Γ ⊢[PRAAx] ZT.eq (power x (succ k)) (power x k*value x) := by
  apply ZT.derive
  exact (eval_value_congr (powerCode_succ x k)).trans (eval_value_code _)

/-! ## The actual factorial quotient weight -/

/-- `N!/k!`, computed without a partial quotient. -/
def weight (N k : PTm n) : PTm n := binom N k*fact (monus N k)

ipra_subst weight [fact, binom]

theorem weight_exact (N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] fact k*weight N k ≐ fact N := by
  unfold weight; ipra_alg with [binom_eq hk]

theorem weight_self (N : PTm n) : Γ ⊢[PRAAx] weight N N ≐ one :=
  mul_cancel (fact_pos N) (by ipra_alg with [weight_exact N N (le_refl N)])

theorem weight_step (N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] weight (succ N) k ≐ succ N*weight N k := by
  refine mul_cancel (fact_pos k) ?_
  ipra_alg with [weight_exact (succ N) k (le_trans hk (le_succ_self N)), fact_succ N zero, weight_exact N k hk]

theorem weight_quotient (N k : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] quo (fact N) (fact k) ≐ weight N k :=
  quo_of_eq (fact_pos k) (weight_exact N k hk).eqSymm

/-! ## Literal value and termwise derivative sums -/

def scalar (N k D : PTm n) : PTm n := weight N k*pw D (monus N k)
def dscalar (N k D : PTm n) : PTm n := succ k*scalar N (succ k) D

ipra_subst scalar
ipra_subst dscalar

/-- Packed persistent data: `(N,(x,D))`. -/
def pBody : PTm 2 := scalar (fstT (var 1)) (var 0) (sndT (sndT (var 1)))*
  (power (fstT (sndT (var 1))) (var 0)).pos
def mBody : PTm 2 := scalar (fstT (var 1)) (var 0) (sndT (sndT (var 1)))*
  (power (fstT (sndT (var 1))) (var 0)).neg
def dpBody : PTm 2 := dscalar (fstT (var 1)) (var 0) (sndT (sndT (var 1)))*
  (power (fstT (sndT (var 1))) (var 0)).pos
def dmBody : PTm 2 := dscalar (fstT (var 1)) (var 0) (sndT (sndT (var 1)))*
  (power (fstT (sndT (var 1))) (var 0)).neg
def data (N x D : PTm n) : PTm n := pairT N (pairT x D)
def sum (b : PTm 2) (r N x D : PTm n) : PTm n := ap2 (sumF b) r (data N x D)
def exponential (x D N : PTm n) : ZT n := ⟨sum pBody (succ N) N x D,sum mBody (succ N) N x D⟩
def derivative (x D N : PTm n) : ZT n := ⟨sum dpBody N N x D,sum dmBody N N x D⟩

ipra_subst data
ipra_subst sum
ipra_subst exponential [ZT.subst]
ipra_subst derivative [ZT.subst]

theorem scalar_self (N D : PTm n) : Γ ⊢[PRAAx] scalar N N D ≐ one :=
  (congrMul (weight_self N) ((congrAp2 powF (monus_self N) (.eqRefl D)).eqTrans (pw_zero D))).eqTrans (one_mul one)

theorem scalar_step (N k D : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] scalar (succ N) k D ≐ (succ N*D)*scalar N k D := by
  have p := (congrAp2 powF (monus_succ_le hk) (.eqRefl D)).eqTrans (pw_succ D (monus N k))
  ipra_alg with [weight_step N k hk, p] using [scalar]

theorem scalar_congr {N N' k k' D D' : PTm n}
    (hN : Γ ⊢[PRAAx] N ≐ N') (hk : Γ ⊢[PRAAx] k ≐ k') (hD : Γ ⊢[PRAAx] D ≐ D') :
    Γ ⊢[PRAAx] scalar N k D ≐ scalar N' k' D' := by
  have h := Prf.eqCongr (Ax := PRAAx) (Γ := Γ) (scalar (var 0) (var 1) (var 2) : PTm 3)
    (σ := ![N,k,D]) (σ' := ![N',k',D']) (fun i => by fin_cases i <;> assumption)
  simpa using h

theorem body_at (k N x D : PTm n) :
    Γ ⊢[PRAAx] (inst2 pBody k (data N x D) ≐ scalar N k D*(power x k).pos) ⋏
      (inst2 mBody k (data N x D) ≐ scalar N k D*(power x k).neg) := by
  have hn : Γ ⊢[PRAAx] fstT (data N x D) ≐ N := fst_pair _ _
  have hx : Γ ⊢[PRAAx] fstT (sndT (data N x D)) ≐ x := (snd_pair _ _).fstE
  have hd : Γ ⊢[PRAAx] sndT (sndT (data N x D)) ≐ D := (snd_pair _ _).sndE
  have p : inst2 pBody k (data N x D) =
      scalar (fstT (data N x D)) k (sndT (sndT (data N x D)))*
        (power (fstT (sndT (data N x D))) k).pos := by simp [inst2,pBody,power,value]
  have q : inst2 mBody k (data N x D) =
      scalar (fstT (data N x D)) k (sndT (sndT (data N x D)))*
        (power (fstT (sndT (data N x D))) k).neg := by simp [inst2,mBody,power,value]
  rw [p,q]
  exact .andI (congrMul (scalar_congr hn (.eqRefl _) hd) (congrFst (congrAp2 powerF (.eqRefl _) hx)))
    (congrMul (scalar_congr hn (.eqRefl _) hd) (congrSnd (congrAp2 powerF (.eqRefl _) hx)))

def component (positive : Bool) (a : ZT n) : PTm n := if positive then a.pos else a.neg
def body (differentiate positive : Bool) : PTm 2 :=
  if differentiate then (if positive then dpBody else dmBody) else (if positive then pBody else mBody)

theorem dbody_at (k N x D : PTm n) :
    Γ ⊢[PRAAx] (inst2 dpBody k (data N x D) ≐ dscalar N k D*(power x k).pos) ⋏
      (inst2 dmBody k (data N x D) ≐ dscalar N k D*(power x k).neg) := by
  have hn : Γ ⊢[PRAAx] fstT (data N x D) ≐ N := fst_pair _ _
  have hx : Γ ⊢[PRAAx] fstT (sndT (data N x D)) ≐ x := (snd_pair _ _).fstE
  have hd : Γ ⊢[PRAAx] sndT (sndT (data N x D)) ≐ D := (snd_pair _ _).sndE
  have p : inst2 dpBody k (data N x D) =
      dscalar (fstT (data N x D)) k (sndT (sndT (data N x D)))*
        (power (fstT (sndT (data N x D))) k).pos := by simp [inst2,dpBody,power,value]
  have q : inst2 dmBody k (data N x D) =
      dscalar (fstT (data N x D)) k (sndT (sndT (data N x D)))*
        (power (fstT (sndT (data N x D))) k).neg := by simp [inst2,dmBody,power,value]
  rw [p,q]
  have ds : Γ ⊢[PRAAx] dscalar (fstT (data N x D)) k (sndT (sndT (data N x D))) ≐ dscalar N k D :=
    congrMul (.eqRefl _) (scalar_congr hn (.eqRefl _) hd)
  exact .andI (congrMul ds (congrFst (congrAp2 powerF (.eqRefl _) hx)))
    (congrMul ds (congrSnd (congrAp2 powerF (.eqRefl _) hx)))

theorem body_at_component (d p : Bool) (k N x D : PTm n) :
    Γ ⊢[PRAAx] inst2 (body d p) k (data N x D) ≐
      (if d then dscalar N k D else scalar N k D)*component p (power x k) := by
  cases d <;> cases p
  · exact Prf.andE₂ (body_at k N x D)
  · exact Prf.andE₁ (body_at k N x D)
  · exact Prf.andE₂ (dbody_at k N x D)
  · exact Prf.andE₁ (dbody_at k N x D)

theorem body_step (d p : Bool) (k N x D : PTm n)
    (hk : Γ ⊢[PRAAx] le (if d then succ k else k) N) :
    Γ ⊢[PRAAx] inst2 (body d p) k (data (succ N) x D) ≐
      (succ N*D)*inst2 (body d p) k (data N x D) := by
  have a := body_at_component (Γ := Γ) d p k (succ N) x D
  have b := body_at_component (Γ := Γ) d p k N x D
  cases d
  · ipra_alg with [a, b, scalar_step N k D hk]
  · simp only [if_true] at a b
    ipra_alg with [a, b, scalar_step N (succ k) D hk] using [dscalar]

theorem prefix_step (d p : Bool) (N x D : PTm n) :
    Γ ⊢[PRAAx] sum (body d p) (if d then N else succ N) (succ N) x D ≐
      (succ N*D)*sum (body d p) (if d then N else succ N) N x D := by
  apply sum_scale
  ipra_enter [hk]
  cases d
  · exact body_step false p (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift D) ((succ_monus_succ _ _).eqSymm.eqTrans hk)
  · exact body_step true p (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift D) hk

theorem endpoint (d p : Bool) (N x D : PTm n) :
    Γ ⊢[PRAAx] inst2 (body d p) (if d then N else succ N) (data (succ N) x D) ≐
      (if d then succ N else one)*component p (power x (if d then N else succ N)) := by
  have a := body_at_component (Γ := Γ) d p (if d then N else succ N) (succ N) x D
  cases d
  · exact a.eqTrans (congrMul (scalar_self (succ N) D) (.eqRefl _))
  · exact a.eqTrans (congrMul (congrMul (.eqRefl _) (scalar_self (succ N) D)) (.eqRefl _))
      |>.eqTrans (by simp only [if_true]; ipra_ring)

theorem component_recurrence (d p : Bool) (N x D : PTm n) :
    Γ ⊢[PRAAx] sum (body d p) (succ (if d then N else succ N)) (succ N) x D ≐
      (succ N*D)*sum (body d p) (if d then N else succ N) N x D +
        (if d then succ N else one)*component p (power x (if d then N else succ N)) :=
  (sum_succ' (body d p) _ (data (succ N) x D)).eqTrans
    (congrAdd (prefix_step d p N x D) (endpoint d p N x D))

theorem exponential_recurrence (x D N : PTm n) : Γ ⊢[PRAAx]
    ZT.eq (exponential x D (succ N))
      (ZT.ofNat (succ N*D)*exponential x D N+power x (succ N)) := by
  have p := natEq (component_recurrence (Γ := Γ) false true N x D)
  have q := natEq (component_recurrence (Γ := Γ) false false N x D)
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [exponential,ZT.toZ]
  simp only [body,component,Bool.false_eq_true,if_false,if_true] at p q
  ipra_simps
  linear_combination p-q

theorem derivative_recurrence (x D N : PTm n) : Γ ⊢[PRAAx]
    ZT.eq (derivative x D (succ N))
      (ZT.ofNat (succ N*D)*derivative x D N+ZT.ofNat (succ N)*power x N) := by
  have p := natEq (component_recurrence (Γ := Γ) true true N x D)
  have q := natEq (component_recurrence (Γ := Γ) true false N x D)
  apply ZT.derive
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
  simp only [derivative,ZT.toZ]
  simp only [body,component,Bool.false_eq_true,if_false,if_true] at p q
  ipra_simps
  linear_combination p-q

theorem exponential_zero (x D : PTm n) : Γ ⊢[PRAAx] ZT.eq (exponential x D zero) (ZT.natLit 1) := by
  have p := natEq (sum_succ' (Γ := Γ) pBody zero (data zero x D))
  have q := natEq (sum_succ' (Γ := Γ) mBody zero (data zero x D))
  have zp := natEq (sum_zero (Γ := Γ) pBody (data zero x D))
  have zq := natEq (sum_zero (Γ := Γ) mBody (data zero x D))
  have ep := natEq (Prf.andE₁ (body_at (Γ := Γ) zero zero x D))
  have eq := natEq (Prf.andE₂ (body_at (Γ := Γ) zero zero x D))
  have w := natEq (scalar_self (Γ := Γ) zero D)
  have i := ZT.toZ_eq (power_zero (Γ := Γ) x)
  apply ZT.derive
  simp only [exponential,ZT.toZ_natLit,ZT.toZ,sum] at i ⊢
  ipra_simps
  rw [p,q,zp,zq,ep,eq,w]
  linear_combination i

theorem derivative_zero (x D : PTm n) : Γ ⊢[PRAAx] ZT.eq (derivative x D zero) (ZT.natLit 0) := by
  have p := natEq (sum_zero (Γ := Γ) dpBody (data zero x D))
  have q := natEq (sum_zero (Γ := Γ) dmBody (data zero x D))
  apply ZT.derive
  rw [ZT.toZ_natLit]
  simp only [derivative,ZT.toZ,sum]
  ipra_simps
  linear_combination p-q

def differentialFormula (x D N : PTm n) : Fm PTm n :=
  ZT.eq (ZT.ofNat D*derivative x D N+power x N) (exponential x D N)

ipra_subst differentialFormula

/-- The literal finite exponential's derivative differs from itself by
exactly its last homogeneous term. This holds even at the totalized `D=0`. -/
theorem differential_residual (x D N : PTm n) : Γ ⊢[PRAAx] differentialFormula x D N := by
  ipra_induct N using [subst_differentialFormula]
  · have a := ZT.toZ_eq (exponential_zero (Γ := Γ) x D)
    have b := ZT.toZ_eq (derivative_zero (Γ := Γ) x D)
    have c := ZT.toZ_eq (power_zero (Γ := Γ) x)
    apply ZT.derive
    simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat]
    simp only [ZT.toZ_natLit] at a b c
    linear_combination Groth.ι (Q.mk Γ D)*b+c-a
  · ipra_step [ih]
    let Δ : List (Fm PTm (n+1)) :=
      differentialFormula (Syn.shift x) (Syn.shift D) (var 0) :: Γ.map Fm.shift
    change Δ ⊢[PRAAx] differentialFormula (Syn.shift x) (Syn.shift D) (succ (var 0))
    have ihz := ZT.toZ_eq (Γ := Δ) ih
    have a := ZT.toZ_eq (exponential_recurrence (Γ := Δ) (Syn.shift x) (Syn.shift D) (var 0))
    have b := ZT.toZ_eq (derivative_recurrence (Γ := Δ) (Syn.shift x) (Syn.shift D) (var 0))
    apply ZT.derive
    simp only [differentialFormula,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Syn.shift] at ihz a b ⊢
    ipra_simps
    linear_combination Groth.ι (Q.mk Δ (subst (fun i => var i.succ) D))*b-a+
      (Groth.ι (Q.mk Δ (var 0))+1)*Groth.ι (Q.mk Δ (subst (fun i => var i.succ) D))*ihz

/-! ## Exact rational term interpretation and executable certificate -/

def denominator (D N : PTm n) : PTm n := fact N*pw D N

ipra_subst denominator [fact]

/-- Each actual summand, divided by `N!D^N`, has exactly coefficient
`1/(k!D^k)`. This is the literal exponential finite sum, not a definition
through a differential recurrence. -/
theorem coefficient_clearing (N k D : PTm n) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] (fact k*pw D k)*scalar N k D ≐ denominator D N := by
  have p := (congrAp2 powF (eq_add_of_le hk) (.eqRefl D)).eqTrans (pw_add D k (monus N k))
  ipra_alg with [weight_exact N k hk, p] using [scalar, denominator]

theorem denominator_positive (D N : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (denominator D N) := by
  have d : Γ ⊢[PRAAx] D ≐ succ (pred D) :=
    LeanProofs.IPRA.AnalyticNumberTheory.Primes.eq_succ_pred ((eq_add_of_le hD).eqTrans (by ipra_ring))
  have p := pos_mul (fact_pos N) (LeanProofs.IPRA.AnalyticNumberTheory.Valuation.pw_pos' d N)
  ipra_le! with [p] using [denominator]

/-- Actual output: `(signed numerator,(signed formal derivative,positive denominator))`. -/
def program (x D N : PTm n) : PTm n :=
  pairT (code (exponential x D N)) (pairT (code (derivative x D N)) (denominator D N))
def programF : PR 3 := PTm.toPR (program (var 0) (var 1) (var 2))

ipra_subst program

theorem program_at (x D N : PTm n) :
    Γ ⊢[PRAAx] ap3 programF x D N ≐ program x D N := by
  simpa [programF,ap3] using toPR_eq (Γ := Γ) (program (var 0) (var 1) (var 2) : PTm 3) ![x,D,N]

theorem power_program_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (ZT.eq (power (var 0) zero) (ZT.natLit 1) ⋏
        ZT.eq (power (var 0) (succ (var 1))) (power (var 0) (var 1)*value (var 0))) :=
  closeUniv 2 (.andI (power_zero _) (power_succ _ _))

theorem literal_coefficient_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (le (var 1) (var 0) ⟶
        ((fact (var 1)*weight (var 0) (var 1) ≐ fact (var 0)) ⋏
          ((quo (fact (var 0)) (fact (var 1)) ≐ weight (var 0) (var 1)) ⋏
            ((fact (var 1)*pw (var 2) (var 1))*scalar (var 0) (var 1) (var 2) ≐ denominator (var 2) (var 0))))) :=
  closeUniv 3 (.impI (.andI (weight_exact _ _ Prf.hyp0)
    (.andI (weight_quotient _ _ Prf.hyp0) (coefficient_clearing _ _ _ Prf.hyp0))))

theorem literal_recurrences_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (ZT.eq (exponential (var 0) (var 1) (succ (var 2)))
        (ZT.ofNat (succ (var 2)*var 1)*exponential (var 0) (var 1) (var 2)+power (var 0) (succ (var 2))) ⋏
      ZT.eq (derivative (var 0) (var 1) (succ (var 2)))
        (ZT.ofNat (succ (var 2)*var 1)*derivative (var 0) (var 1) (var 2)+ZT.ofNat (succ (var 2))*power (var 0) (var 2))) :=
  closeUniv 3 (.andI (exponential_recurrence _ _ _) (derivative_recurrence _ _ _))

theorem literal_differential_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3 (differentialFormula (var 0) (var 1) (var 2)) :=
  closeUniv 3 (differential_residual _ _ _)

theorem literal_program_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      ((ap3 programF (var 0) (var 1) (var 2) ≐ program (var 0) (var 1) (var 2)) ⋏
        ((fstT (program (var 0) (var 1) (var 2)) ≐ code (exponential (var 0) (var 1) (var 2))) ⋏
          ((fstT (sndT (program (var 0) (var 1) (var 2))) ≐ code (derivative (var 0) (var 1) (var 2))) ⋏
            ((sndT (sndT (program (var 0) (var 1) (var 2))) ≐ denominator (var 1) (var 2)) ⋏
              (le one (var 1) ⟶ le one (denominator (var 1) (var 2))))))) :=
  closeUniv 3 (.andI (program_at _ _ _) (.andI (fst_pair _ _)
    (.andI (snd_pair _ _).fstE
      (.andI (snd_pair _ _).sndE
        (.impI (denominator_positive _ _ Prf.hyp0))))))

end LeanProofs.IPRA.Analysis.FiniteExponential
