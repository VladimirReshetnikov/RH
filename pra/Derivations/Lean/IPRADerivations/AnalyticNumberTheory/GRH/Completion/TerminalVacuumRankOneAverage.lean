import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootUnitReserve
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalFiniteUpperProduct
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.GaussianUniformFiniteSumBound
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.DiophantineNumberTheory.SignedEuclidean
import IPRADerivations.Core.EvalTactics

/-! The finite rank-one vacuum average with its original quadratic
phase and (q) theta factors, each raised to (q). A signed numerator
keeps the phase compatible with the given self-dual character. -/

set_option autoImplicit false
set_option maxHeartbeats 240000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRankOneAverage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean
  (remainder subst_remainder remainder_range)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open GaussianRationalFiniteProduct (qprod subst_qprod)
open GaussianRationalFiniteSum (sum)
open GaussianRationalFiniteUpperProduct (factorsBounded uniform_product_bound)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (power subst_power bound_congr bounded_product_one_right)
open GaussianUniformFiniteSumBound (summandsBounded uniform_sum_bound)
open MetricTactics (bounded_power_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def phaseOrder (K : PTm n) := two*(K*K)

def phaseNumerator (a : ZT 2) (j x : PTm n) : ZT n := ⟨inst2 a.pos j x,inst2 a.neg j x⟩

def phase (a : ZT 2) (p K j x : PTm n) :=
  rootSample p (phaseOrder K) (remainder (phaseNumerator a j x) (phaseOrder K))

def factorData (q j x : PTm n) := pairT q (pairT j x)

def factorBody (θ : PTm 3) : PTm 2 :=
  power (inst3 θ (var 0) (fstT (sndT (var 1))) (sndT (sndT (var 1)))) (fstT (var 1))

def product (θ : PTm 3) (q j x : PTm n) := qprod (factorBody θ) q (factorData q j x)

def data (p K q x : PTm n) := pairT (pairT p K) (pairT q x)

def term (θ : PTm 3) (a : ZT 2) (p K q j x : PTm n) :=
  qmul (phase a p K j x) (product θ q j x)

def body (θ : PTm 3) (a : ZT 2) : PTm 2 :=
  term θ a (fstT (fstT (var 1))) (sndT (fstT (var 1))) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

def observed (θ : PTm 3) (a : ZT 2) (p K q N x : PTm n) := sum (body θ a) N (data p K q x)

def thetaBounds (θ : PTm 3) (q x j A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift q) ⟶ bounded (inst3 θ (var 0) (Syn.shift j) (Syn.shift x)) (Syn.shift A) one)

def bounds (θ : PTm 3) (q N x A : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ thetaBounds θ (Syn.shift q) (Syn.shift x) (var 0) (Syn.shift A))

ipra_subst phaseOrder [two]
ipra_subst phaseNumerator [ZT.subst]
ipra_subst phase [subst_rootSample,subst_remainder,subst_phaseNumerator,subst_phaseOrder]
ipra_subst factorData
ipra_subst product [subst_qprod,subst_factorData]
ipra_subst data
ipra_subst term [subst_phase,subst_product]
ipra_subst thetaBounds [Syn.subst_shift,Syn.shift_subst,subst_bounded,one]
ipra_subst bounds [Syn.subst_shift,Syn.shift_subst,subst_thetaBounds]

theorem factor_at (θ : PTm 3) (q j x k : PTm n) :
    Γ ⊢[PRAAx] inst2 (factorBody θ) k (factorData q j x) ≐ power (inst3 θ k j x) q := by
  simp only [factorBody,inst2,subst_power,subst_inst3,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold factorData
  have fields := snd_pair (Γ := Γ) q (pairT j x)
  ipra_congr (power (var 0) (var 1) : PTm 2)
    with [congrInst3 θ (.eqRefl k) ((congrFst fields).eqTrans (fst_pair j x))
      ((congrSnd fields).eqTrans (snd_pair j x)),fst_pair q (pairT j x)] using [subst_power]

theorem term_at (θ : PTm 3) (a : ZT 2) (p K q j x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body θ a) j (data p K q x) ≐ term θ a p K q j x := by
  simp only [body,inst2,subst_term,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  unfold data
  have parameters := fst_pair (Γ := Γ) (pairT p K) (pairT q x)
  have values := snd_pair (Γ := Γ) (pairT p K) (pairT q x)
  ipra_congr (term θ a (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [(congrFst parameters).eqTrans (fst_pair p K),(congrSnd parameters).eqTrans (snd_pair p K),
      (congrFst values).eqTrans (fst_pair q x),.eqRefl j,(congrSnd values).eqTrans (snd_pair q x)]
    using [subst_term]

/-- This estimates the whole original tensor of theta factors at one
shift. Its repeated power has total exponent (q^2). -/
theorem product_bound (θ : PTm 3) (q j x A : PTm n) (h : Γ ⊢[PRAAx] thetaBounds θ q x j A) :
    Γ ⊢[PRAAx] bounded (product θ q j x) (pw A (q*q)) one := by
  let S (v : PTm n) := Syn.shift v
  have moved : Γ.map Fm.shift ⊢[PRAAx] thetaBounds θ (S q) (S x) (S j) (S A) := by
    simpa only [Fm.shift,S,Syn.shift,subst_thetaBounds] using h.shift
  have factors : Γ ⊢[PRAAx] factorsBounded (factorBody θ) q (factorData q j x) (pw A q) one := by
    unfold factorsBounded
    ipra_enter [hk] using [subst_factorData,pw,one]
    let k : PTm (n+1) := var 0
    let Δ := lt k (S q) :: Γ.map Fm.shift
    have live := moved.wk (ψ := lt k (S q))
    have theta : Δ ⊢[PRAAx] bounded (inst3 θ k (S j) (S x)) (S A) one := by
      have rule : Δ ⊢[PRAAx] lt k (S q) ⟶ bounded (inst3 θ k (S j) (S x)) (S A) one := by
        simpa only [thetaBounds,Fm.subst_imp,subst_lt,subst_bounded,subst_inst3,Syn.subst_var,
          Syn.inst_zero,Syn.subst_inst_shift,one,PTm.subst_succ,PTm.subst_zero] using live.allE k
      exact rule.impE hk
    exact bound_congr (factor_at θ (S q) (S j) (S x) k).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_power_one theta)
  exact bound_congr (.eqRefl _) (pw_pow A q q) (pw_base_one q)
    (uniform_product_bound (factorBody θ) q (factorData q j x) (pw A q) one (le_refl _) factors)

theorem term_bound (θ : PTm 3) (a : ZT 2) (p K q j x A : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] le (num 552) p) (h : Γ ⊢[PRAAx] thetaBounds θ q x j A) :
    Γ ⊢[PRAAx] bounded (term θ a p K q j x) (num 65*pw A (q*q)) (num 64) := by
  have order : Γ ⊢[PRAAx] le one (phaseOrder K) := by unfold phaseOrder; ipra_le! with [hK]
  have root := root_sample_unit_reserve p (phaseOrder K) (remainder (phaseNumerator a j x) (phaseOrder K))
    order (le_of_lt (remainder_range (phaseNumerator a j x) (phaseOrder K) order)) hp
  exact bounded_product_one_right (by ipra_le!) root (product_bound θ q j x A h)

/-- A single bound for the translated theta values pays for the
entire original finite vacuum average, at every supplied embedding. -/
theorem observe_bound (θ : PTm 3) (a : ZT 2) (p K q N x A : PTm n)
    (hK : Γ ⊢[PRAAx] le one K) (hp : Γ ⊢[PRAAx] le (num 552) p)
    (h : Γ ⊢[PRAAx] bounds θ q N x A) :
    Γ ⊢[PRAAx] bounded (observed θ a p K q N x) (N*(num 65*pw A (q*q))) (num 64) := by
  refine uniform_sum_bound (body θ a) N (data p K q x) (num 65*pw A (q*q)) (num 64) (by ipra_le!) ?_
  let S (v : PTm n) := Syn.shift v
  have moved : Γ.map Fm.shift ⊢[PRAAx] bounds θ (S q) (S N) (S x) (S A) := by
    simpa only [Fm.shift,S,Syn.shift,subst_bounds] using h.shift
  unfold summandsBounded
  ipra_enter [hj] with [hK,hp] using [subst_data,pw,one,PTm.subst_num]
  let j : PTm (n+1) := var 0
  let Δ := lt j (S N) :: Γ.map Fm.shift
  have live := moved.wk (ψ := lt j (S N))
  have factors : Δ ⊢[PRAAx] thetaBounds θ (S q) (S x) j (S A) := by
    have rule : Δ ⊢[PRAAx] lt j (S N) ⟶ thetaBounds θ (S q) (S x) j (S A) := by
      simpa only [bounds,Fm.subst_imp,subst_lt,subst_thetaBounds,Syn.subst_var,
        Syn.inst_zero,Syn.subst_inst_shift] using live.allE j
    exact rule.impE hj
  exact bound_congr (term_at θ a (S p) (S K) (S q) j (S x)).eqSymm (.eqRefl _) (.eqRefl _)
    (term_bound θ a (S p) (S K) (S q) j (S x) (S A) hK hp factors)

#print axioms observe_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRankOneAverage
