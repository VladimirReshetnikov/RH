import IPRADerivations.AnalyticNumberTheory.GRH.Completion.CyclotomicProgramTable
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.SumPhi

/-!
# The degree of the computed `Φ_n` is `φ(n)`

Notation as in `CyclotomicProgramTable`: `table N` lists the computed coefficient lists of
`Φ_0, …, Φ_N`, `cyclotomicList n` is the list of `Φ_n`, `cyclotomicDegree n` its length minus one,
`divisorProduct T m` the product of the lists `T_d` over `1 ≤ d < m`, `d ∣ m`. A list of length `L`
has degree `L − 1`.

The degree of a computed list is read from its length only, and lengths add under the rational
convolution product (`RationalPolynomialProductGaussianEmbedding.product_length`). So the degree
bookkeeping needs no exactness of the divisions:

* `stage_degree`: the degree of `divisorStage T m d` is `Σ_{1 ≤ e < d, e ∣ m} deg T_e`
  (`degreeBody`), for arbitrary terms;
* `step_degree`: `deg (cyclotomicStep P k) = (k+1) − deg P` (both branches of the step);
* `cyclotomic_degree_succ`: `deg Φ_(N+1) = (N+1) − deg P_(N+1)`, `P_(N+1)` the divisor product;
* `cyclotomic_degree_phi`: **for every term `n ≥ 1`, `deg Φ_n = φ(n)`**. Strong induction (a
  bounded formula over the table, `phiUpTo`): if `deg Φ_d = φ(d)` for `1 ≤ d ≤ N`, the divisor
  product of `N+1` has degree `Σ_{d ∣ N+1, d ≤ N} φ(d)`, which is `(N+1) − φ(N+1)` by
  `SumPhi.sum_phi_at` (`Σ_{d ∣ n} φ(d) = n`);
* `divisor_degree`: `deg P_(N+1) + φ(N+1) = N+1`.

Nothing is assumed: these are theorems for arbitrary terms in an arbitrary context. They say
nothing about the coefficients (in particular not that the divisions are exact or that the
leading coefficient of the computed `Φ_n` is one).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactDegree

open_ipra
open LeanProofs.IPRA.Analysis
open RationalPolynomialProductGaussianEmbedding (product product_length)
open CyclotomicProgramMonicLists (cyclotomicStep binomialFull strip quotientDigits)
open CyclotomicProgramDivisorProduct (divisorStep divisorStage divisorProduct stage_succ stage_zero)
open CyclotomicProgramTable (table cyclotomicList cyclotomicDegree table_entry cyclotomic_list_succ)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi totBody)
open LeanProofs.IPRA.AnalyticNumberTheory.SumPhi (dpB inst2_dp sum_phi_at)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_length)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr subst_length)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Small facts -/

theorem degree_congr {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] pred (length A) ≐ pred (length B) :=
  congrPred (congrFst h)

theorem phi_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) : Γ ⊢[PRAAx] phi a ≐ phi b :=
  congrAp2 (sumF totBody) h h

theorem phi_zero : Γ ⊢[PRAAx] phi (zero : PTm n) ≐ zero := sum_zero _ _

theorem cyclotomic_degree_congr {a b : PTm n} (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] cyclotomicDegree a ≐ cyclotomicDegree b := by
  ipra_congr (cyclotomicDegree (var 0) : PTm 1) with [h]

/-- `m mod m = 0` for `m ≥ 1`. -/
theorem rem_self_pos {m : PTm n} (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) : Γ ⊢[PRAAx] rem m m ≐ zero :=
  (congrAp2 remF (by ipra_ring : Γ ⊢[PRAAx] m ≐ zero + m * one) (.eqRefl m)).eqTrans
    ((Division.div_mod_add_mul hm).andE₂.eqTrans (rem_zero m))

/-! ### The degree of the divisor product -/

/-- `[1 ≤ e] · [e ∣ m] · deg T_e`, over `0 = e`, `1 = (T, m)`. -/
def degreeBody : PTm 2 :=
  Signum.sg (var 0) * (eqb (rem (sndT (var 1)) (var 0)) zero * pred (length (entry (fstT (var 1)) (var 0))))

theorem degree_body_raw (T m e : PTm n) : inst2 degreeBody e (pairT T m) =
    Signum.sg e * (eqb (rem (sndT (pairT T m)) e) zero * pred (length (entry (fstT (pairT T m)) e))) := by
  simp [degreeBody, inst2, Signum.sg]

theorem degree_body_at (T m e : PTm n) : Γ ⊢[PRAAx] inst2 degreeBody e (pairT T m) ≐
    Signum.sg e * (eqb (rem m e) zero * pred (length (entry T e))) := by
  rw [degree_body_raw]
  have hr : Γ ⊢[PRAAx] eqb (rem (sndT (pairT T m)) e) zero ≐ eqb (rem m e) zero := by
    ipra_congr (eqb (var 0) zero : PTm 1) with [congrAp2 remF (snd_pair T m) (.eqRefl e)]
  exact congrMul (.eqRefl _) (congrMul hr (degree_congr (entry_congr (fst_pair T m) (.eqRefl e))))

/-- One step of the fold adds the degree of the new factor. -/
theorem stage_degree_succ (T m d : PTm n) :
    Γ ⊢[PRAAx] pred (length (divisorStage T m (succ d))) ≐
      pred (length (divisorStage T m d)) + inst2 degreeBody d (pairT T m) := by
  let A := divisorStage T m d
  let B := entry T d
  refine (degree_congr (stage_succ T m d)).eqTrans ?_
  refine .eqTrans ?_ (congrAdd (.eqRefl _) (degree_body_at T m d).eqSymm)
  refine .orE (zero_or_succ d) ?_ ?_
  · have s0 : (d ≐ zero) :: Γ ⊢[PRAAx] Signum.sg d ≐ zero :=
      (Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero
    have keep : (d ≐ zero) :: Γ ⊢[PRAAx] divisorStep T m d A ≐ A :=
      RationalArithmetic.select_zero _ _ _ s0
    have term : (d ≐ zero) :: Γ ⊢[PRAAx]
        Signum.sg d * (eqb (rem m d) zero * pred (length B)) ≐ zero :=
      (congrMul s0 (.eqRefl _)).eqTrans (zero_mul _)
    exact (degree_congr keep).eqTrans ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) term.eqSymm))
  · let Δ := (d ≐ succ (pred d)) :: Γ
    have s1 : Δ ⊢[PRAAx] Signum.sg d ≐ one := (Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _)
    have inner : Δ ⊢[PRAAx] divisorStep T m d A ≐
        RationalArithmetic.select (Signum.sg (rem m d))
          (product A B (pred (length A)) (pred (length B))) A :=
      RationalArithmetic.select_one _ _ _ s1
    refine (degree_congr inner).eqTrans ?_
    refine .orE (zero_or_succ (rem m d)) ?_ ?_
    · have pick : (rem m d ≐ zero) :: Δ ⊢[PRAAx] RationalArithmetic.select (Signum.sg (rem m d))
          (product A B (pred (length A)) (pred (length B))) A ≐
          product A B (pred (length A)) (pred (length B)) :=
        RationalArithmetic.select_zero _ _ _ ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero)
      have e1 : (rem m d ≐ zero) :: Δ ⊢[PRAAx] eqb (rem m d) zero ≐ one := eqb_of_eq Prf.hyp0
      have term : (rem m d ≐ zero) :: Δ ⊢[PRAAx]
          Signum.sg d * (eqb (rem m d) zero * pred (length B)) ≐ pred (length B) :=
        (congrMul s1.wk (congrMul e1 (.eqRefl _))).eqTrans (by ipra_ring)
      exact (degree_congr pick).eqTrans ((congrPred (product_length _ _ _ _)).eqTrans
        ((pred_succ _).eqTrans (congrAdd (.eqRefl _) term.eqSymm)))
    · let Θ := (rem m d ≐ succ (pred (rem m d))) :: Δ
      have pick : Θ ⊢[PRAAx] RationalArithmetic.select (Signum.sg (rem m d))
          (product A B (pred (length A)) (pred (length B))) A ≐ A :=
        RationalArithmetic.select_one _ _ _ ((Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _))
      have e0 : Θ ⊢[PRAAx] eqb (rem m d) zero ≐ zero :=
        eqb_of_ne (.impI (succ_ne_zero' _ (Prf.hyp1.eqSymm.eqTrans Prf.hyp0)))
      have term : Θ ⊢[PRAAx] Signum.sg d * (eqb (rem m d) zero * pred (length B)) ≐ zero :=
        (congrMul (.eqRefl _) ((congrMul e0 (.eqRefl _)).eqTrans (zero_mul _))).eqTrans (mul_zero _)
      exact (degree_congr pick).eqTrans ((add_zero _).eqSymm.eqTrans (congrAdd (.eqRefl _) term.eqSymm))

/-- **The degree of the fold.** `deg (divisorStage T m d) = Σ_{e<d} [1 ≤ e][e ∣ m] deg T_e`. -/
theorem stage_degree (T m d : PTm n) :
    Γ ⊢[PRAAx] pred (length (divisorStage T m d)) ≐ ap2 (sumF degreeBody) d (pairT T m) := by
  have all : Γ ⊢[PRAAx] .all (pred (length (divisorStage (Syn.shift T) (Syn.shift m) (var 0))) ≐
      ap2 (sumF degreeBody) (var 0) (pairT (Syn.shift T) (Syn.shift m))) := by
    ipra_qfind [subst_length, CyclotomicProgramDivisorProduct.subst_divisorStage, subst_ap2, subst_pairT]
    · exact (degree_congr (stage_zero T m)).eqTrans
        ((congrPred (GaussianRationalMonicReduction.singleton_length _)).eqTrans
          ((pred_succ _).eqTrans (sum_zero _ _).eqSymm))
    · exact (stage_degree_succ _ _ _).eqTrans
        ((congrAdd Prf.hyp0 (.eqRefl _)).eqTrans (sum_succ' _ _ _).eqSymm)
  simpa only [Fm.subst_eq, subst_length, CyclotomicProgramDivisorProduct.subst_divisorStage, subst_ap2,
    subst_pairT, LeanProofs.IPRA.PTm.subst_pred, Syn.subst_var, Syn.inst_zero, Syn.subst_inst_shift]
    using all.allE d

/-! ### The degree of one division step -/

/-- **The degree of the quotient list.** `deg (cyclotomicStep P k) = (k+1) − deg P`. -/
theorem step_degree (P k : PTm n) :
    Γ ⊢[PRAAx] pred (length (cyclotomicStep P k)) ≐ monus (succ k) (pred (length P)) := by
  refine .orE (zero_or_succ (pred (length P))) ?_ ?_
  · have pick : (pred (length P) ≐ zero) :: Γ ⊢[PRAAx] cyclotomicStep P k ≐ binomialFull k :=
      RationalArithmetic.select_zero _ _ _ ((Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero)
    exact (degree_congr pick).eqTrans ((congrPred (sequence_length _ _ _)).eqTrans ((pred_succ _).eqTrans
      ((monus_zero _).eqSymm.eqTrans (congrMonus (.eqRefl _) Prf.hyp0.eqSymm))))
  · have pick : (pred (length P) ≐ succ (pred (pred (length P)))) :: Γ ⊢[PRAAx] cyclotomicStep P k ≐
        strip (quotientDigits P k) (pred (length P)) k :=
      RationalArithmetic.select_one _ _ _ ((Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _))
    exact (degree_congr pick).eqTrans ((congrPred (sequence_length _ _ _)).eqTrans (pred_succ _))

/-- `deg Φ_(N+1) = (N+1) − deg P_(N+1)`. -/
theorem cyclotomic_degree_succ (N : PTm n) :
    Γ ⊢[PRAAx] cyclotomicDegree (succ N) ≐
      monus (succ N) (pred (length (divisorProduct (table N) (succ N)))) :=
  (degree_congr (cyclotomic_list_succ N)).eqTrans (step_degree _ _)

/-! ### Strong induction: `deg Φ_d = φ(d)` for `1 ≤ d ≤ N` -/

/-- `deg Φ_d = φ(d)` for every `1 ≤ d < N+1`. -/
def phiUpTo (N : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift (succ N)) ⟶ le one (var 0) ⟶ cyclotomicDegree (var 0) ≐ phi (var 0))

ipra_subst phiUpTo [Syn.subst_shift, Syn.shift_subst]

def phiUpToSyntax (N : PTm n) : BFm n :=
  .all (succ N) (.imp (BFm.le one (var 0)) (.eq (cyclotomicDegree (var 0)) (phi (var 0))))
theorem phi_formula (N : PTm n) : formula (phiUpToSyntax N) = phiUpTo N := rfl

theorem phi_up_to_at (N d : PTm n) (h : Γ ⊢[PRAAx] phiUpTo N) (hd : Γ ⊢[PRAAx] lt d (succ N))
    (h1 : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] cyclotomicDegree d ≐ phi d := by
  have rule : Γ ⊢[PRAAx] lt d (succ N) ⟶ le one d ⟶ cyclotomicDegree d ≐ phi d := by
    simpa [phiUpTo] using h.allE d
  exact .impE (.impE rule hd) h1

/-- The terms of the divisor-degree sum and of the divisor sum of `φ` agree below `N+1`. -/
theorem term_match (N e : PTm n) (ih : Γ ⊢[PRAAx] phiUpTo N) (he : Γ ⊢[PRAAx] lt e (succ N)) :
    Γ ⊢[PRAAx] inst2 degreeBody e (pairT (table N) (succ N)) ≐ inst2 dpB e (succ N) := by
  rw [inst2_dp]
  refine (degree_body_at _ _ _).eqTrans ?_
  refine .orE (zero_or_succ e) ?_ ?_
  · have s0 : (e ≐ zero) :: Γ ⊢[PRAAx] Signum.sg e ≐ zero :=
      (Common.congrSg Prf.hyp0).eqTrans Signum.sg_zero
    have p0 : (e ≐ zero) :: Γ ⊢[PRAAx] phi e ≐ zero := (phi_congr Prf.hyp0).eqTrans phi_zero
    exact ((congrMul s0 (.eqRefl _)).eqTrans (zero_mul _)).eqTrans
      ((mul_zero _).eqSymm.eqTrans (congrMul (.eqRefl _) p0.eqSymm))
  · let Δ := (e ≐ succ (pred e)) :: Γ
    have s1 : Δ ⊢[PRAAx] Signum.sg e ≐ one := (Common.congrSg Prf.hyp0).eqTrans (Signum.sg_succ _)
    have h1 : Δ ⊢[PRAAx] le one e := lt_congr (.eqRefl _) Prf.hyp0.eqSymm (zero_lt_succ _)
    have below : Δ ⊢[PRAAx] le e N := (succ_monus_succ _ _).eqSymm.eqTrans he.wk
    have deg : Δ ⊢[PRAAx] pred (length (entry (table N) e)) ≐ phi e :=
      (degree_congr (table_entry N e below)).eqTrans (phi_up_to_at N e ih.wk he.wk h1)
    exact (congrMul s1 (congrMul (.eqRefl _) deg)).eqTrans (one_mul _)

/-- **The divisor-sum identity for the computed degrees.** `deg P_(N+1) + φ(N+1) = N+1`, given
`deg Φ_d = φ(d)` for `1 ≤ d ≤ N`. -/
theorem divisor_degree_of (N : PTm n) (ih : Γ ⊢[PRAAx] phiUpTo N) :
    Γ ⊢[PRAAx] pred (length (divisorProduct (table N) (succ N))) + phi (succ N) ≐ succ N := by
  have hm : Γ ⊢[PRAAx] succ N ≐ succ (pred (succ N)) := congrSucc (pred_succ N).eqSymm
  have terms : Γ ⊢[PRAAx] ap2 (sumF degreeBody) (succ N) (pairT (table N) (succ N)) ≐
      ap2 (sumF dpB) (succ N) (succ N) := by
    refine sum_congr_bounded degreeBody dpB (pairT (table N) (succ N)) (succ N) (succ N) ?_
    ipra_enter [he] with [ih]
    exact term_match _ _ ih he
  have last : Γ ⊢[PRAAx] inst2 dpB (succ N) (succ N) ≐ phi (succ N) := by
    rw [inst2_dp]
    exact (congrMul (eqb_of_eq (rem_self_pos hm)) (.eqRefl _)).eqTrans (one_mul _)
  have total : Γ ⊢[PRAAx] ap2 (sumF dpB) (succ N) (succ N) + phi (succ N) ≐ succ N :=
    (congrAdd (.eqRefl _) last.eqSymm).eqTrans ((sum_succ' dpB (succ N) (succ N)).eqSymm.eqTrans
      (sum_phi_at hm))
  exact (congrAdd ((stage_degree (table N) (succ N) (succ N)).eqTrans terms) (.eqRefl _)).eqTrans total

theorem degree_at_succ (N : PTm n) (ih : Γ ⊢[PRAAx] phiUpTo N) :
    Γ ⊢[PRAAx] cyclotomicDegree (succ N) ≐ phi (succ N) :=
  (cyclotomic_degree_succ N).eqTrans
    ((congrMonus (divisor_degree_of N ih).eqSymm (.eqRefl _)).eqTrans (add_monus' _ _))

theorem phi_up_to_zero : Γ ⊢[PRAAx] phiUpTo (zero : PTm n) := by
  unfold phiUpTo
  ipra_enter [hd, h1]
  have d0 := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hd) (zero_le _)
  exact lt_zero_absurd _ (lt_congr (.eqRefl _) d0 h1)

theorem phi_up_to_step (N : PTm n) (ih : Γ ⊢[PRAAx] phiUpTo N) : Γ ⊢[PRAAx] phiUpTo (succ N) := by
  have top := degree_at_succ N ih
  unfold phiUpTo
  ipra_enter [hd, h1] with [ih, top]
  refine .orE (lt_or_le (var 0) (succ (Syn.shift N))) ?_ ?_
  · exact phi_up_to_at _ _ ih.wk Prf.hyp0 h1.wk
  · have same := le_antisymm ((succ_monus_succ _ _).eqSymm.eqTrans hd.wk) Prf.hyp0
    exact (cyclotomic_degree_congr same).eqTrans (top.wk.eqTrans (phi_congr same.eqSymm))

/-- `deg Φ_d = φ(d)` for `1 ≤ d ≤ N`, for every `N`. -/
theorem phi_up_to (N : PTm n) : Γ ⊢[PRAAx] phiUpTo N := by
  let S := phiUpToSyntax (var 0 : PTm (n+1))
  have all : Γ ⊢[PRAAx] .all (phiUpTo (var 0 : PTm (n+1))) := by
    change Γ ⊢[PRAAx] .all (formula S)
    apply Foundations.BoundedSyntaxInduction.induction S
    · simp only [S, phi_formula, subst_phiUpTo, Syn.subst_var, Syn.inst_zero]
      exact phi_up_to_zero
    · simp only [S, phi_formula, subst_phiUpTo, Syn.subst_var, Syn.repl_zero]
      exact phi_up_to_step _ Prf.hyp0
  simpa only [subst_phiUpTo, Syn.subst_var, Syn.inst_zero] using all.allE N

/-! ### Main theorems -/

/-- **The computed `Φ_n` has degree `φ(n)`**, for every term `n ≥ 1`. -/
theorem cyclotomic_degree_phi (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] cyclotomicDegree N ≐ phi N :=
  phi_up_to_at N N (phi_up_to N) (le_refl _) hN

/-- **The degree of the divisor product.** `deg P_(N+1) + φ(N+1) = N+1`, for every term `N`. -/
theorem divisor_degree (N : PTm n) :
    Γ ⊢[PRAAx] pred (length (divisorProduct (table N) (succ N))) + phi (succ N) ≐ succ N :=
  divisor_degree_of N (phi_up_to N)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicExactDegree
