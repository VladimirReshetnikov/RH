import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.PrincipalPrimeFactorTable
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductChain

/-! The common-cutoff principal Dirichlet head at level q m equals the
source head times the original finite mask product, within an explicit
dyadic error. All edge rows share the cutoff, phase clock, root clock and
factor table. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimeProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (pack subst_pack)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_one)
open GaussianRationalHorner (qmul canonical canonical_congr)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (qone qone_bounded bound_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalProductChain (edges product_chain chainBudget)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)
open GaussianDyadicRowTail (cutoff subst_cutoff)
open RawCharacterDyadicRate (gap subst_gap)
open ChangedLevelPrimeChain (level edge subst_level level_start level_end level_step level_positive edge_le_target)
open ChangedLevelPrimeProduct (chainProduct maskProduct chainData chain_at edgeFactor edge_factor_padding chain_product_reindex subst_chainData)
open PrincipalPrimeFactorTable (table clocks pays_prime subst_table subst_clocks prime_edge factor_bound)
open PrincipalTaylorCommonRowError (rawHead subst_rawHead)
open CorrectedCharacterWeightedTail (body)
open ReciprocalDivisorClock (indexed indexed_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def sampleProgram : PTm 11 :=
  rawHead (var 3) (level (var 1) (var 2) (var 0)) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10)
private def sampleBody : PTm 2 := indexed sampleProgram
private def packet (q m L K p a b tp tn den : PTm n) : PTm n := pack ![q,m,L,K,p,a,b,tp,tn,den]

private theorem subst_packet {k : ℕ} (σ : Fin n → PTm k) (q m L K p a b tp tn den : PTm n) :
    Syn.subst σ (packet q m L K p a b tp tn den) = packet (Syn.subst σ q) (Syn.subst σ m) (Syn.subst σ L)
      (Syn.subst σ K) (Syn.subst σ p) (Syn.subst σ a) (Syn.subst σ b) (Syn.subst σ tp) (Syn.subst σ tn) (Syn.subst σ den) := by
  simp only [packet,subst_pack]
  apply congrArg (fun xs : Fin 10 → PTm k => pack xs)
  funext i; fin_cases i <;> rfl

private theorem sample_at (q m L K p a b tp tn den i : PTm n) :
    Γ ⊢[PRAAx] inst2 sampleBody i (packet q m L K p a b tp tn den) ≐ rawHead L (level q m i) K p a b tp tn den := by
  have e := indexed_at (Γ := Γ) sampleProgram i ![q,m,L,K,p,a,b,tp,tn,den]
  have args : (Fin.cases i ![q,m,L,K,p,a,b,tp,tn,den] : Fin 11 → PTm n) = ![i,q,m,L,K,p,a,b,tp,tn,den] := by
    funext j; fin_cases j <;> rfl
  rw [args] at e
  simpa [sampleBody,packet,sampleProgram,subst_rawHead,subst_level,Syn.subst_var] using e

private theorem change_level {q q' : PTm n} (L K p a b tp tn den : PTm n) (h : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] rawHead L q K p a b tp tn den ≐ rawHead L q' K p a b tp tn den := by
  ipra_congr (rawHead (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl L,h,.eqRefl K,.eqRefl p,.eqRefl a,.eqRefl b,.eqRefl tp,.eqRefl tn,.eqRefl den]

private def errorBody : PTm 2 := num 16*var 1+one
private def factorRadius : PTm 2 := num 4
def cost (m R : PTm n) : PTm n := chainBudget errorBody factorRadius m R

private theorem edge_estimate (q m L K p a b tp tn den R t i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b) (hl : Γ ⊢[PRAAx] le (cutoff R t) L)
    (hK : Γ ⊢[PRAAx] le (clocks (q*m) L p a b tp tn den) K) (hP : Γ ⊢[PRAAx] le (t+binaryLength (L*num 316)) p) :
    let x := packet q m L K p a b tp tn den
    let y := chainData q m (table q m K p a b tp tn den)
    Γ ⊢[PRAAx] distanceBounded (inst2 sampleBody (succ i) x)
      (qmul (inst2 sampleBody i x) (inst2 ChangedLevelPrimeProduct.chainBody i y)) (num 16*R+one) (unit t) ⋏
      bounded (inst2 ChangedLevelPrimeProduct.chainBody i y) (num 4) one := by
  intro x y
  let Q := level q m i
  let d := edge m i
  let v := rawHead L Q K p a b tp tn den
  let Z := table q m K p a b tp tn den
  have s := level_step q m i hm
  have hQ := level_positive q m i hq hm
  have vcan := sum_canonical (Γ := Γ) body L (PrincipalPrimePrefix.data Q K p a b tp tn den)
  have e₀ := sample_at (Γ := Γ) q m L K p a b tp tn den i
  have e₁ := (sample_at (Γ := Γ) q m L K p a b tp tn den (succ i)).eqTrans (change_level L K p a b tp tn den s.andE₂)
  have f := chain_at (Γ := Γ) i q m Z
  refine s.andE₁.orE ?_ ?_
  · let Δ := (d ≐ one) :: Γ
    have same : Δ ⊢[PRAAx] Q*d ≐ Q := (congrMul (.eqRefl Q) Prf.hyp0).eqTrans (Common.mul_one_right Q)
    have a₁ := e₁.wk.eqTrans (change_level L K p a b tp tn den same)
    have fe := f.wk.eqTrans (edge_factor_padding i q m Z (Prf.hyp0 : Δ ⊢[PRAAx] _))
    have a₀ := (qmul_congr e₀.wk fe).eqTrans (qmul_one_right v vcan.wk)
    exact .andI (distance_congr a₁.eqSymm a₀.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive t) (zero_le _) (distance_refl_zero v _ (unit_positive t))))
      (bound_congr fe.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one (Common.one_le_succ _) qone_bounded))
  · let Δ := Primes.prime d :: Γ
    have hd : Δ ⊢[PRAAx] Primes.prime d := Prf.hyp0
    have fe := f.wk.eqTrans (prime_edge q m K p a b tp tn den i hq.wk hm.wk hd)
    have k := le_trans (pays_prime (q*m) L p a b tp tn den d (edge_le_target q m i hq hm)) hK
    have e := PrincipalPrimeFactor.same_cutoff Q d L K p a b tp tn den R t hQ.wk hd hp.wk hb.wk hn.wk hr.wk hg.wk hl.wk k.wk hP.wk
    exact .andI (distance_congr e₁.wk.eqSymm (qmul_congr e₀.wk fe).eqSymm (.eqRefl _) (.eqRefl _) e)
      (bound_congr fe.eqSymm (.eqRefl _) (.eqRefl _)
        (factor_bound Q K p a b tp tn den d (Common.one_le_of_pos (prime_eq_succ_pred hd)) hn.wk))

theorem mask_product (q m L K p a b tp tn den R t : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one den)
    (hr : Γ ⊢[PRAAx] le one R) (hg : Γ ⊢[PRAAx] gap R a b) (hl : Γ ⊢[PRAAx] le (cutoff R t) L)
    (hK : Γ ⊢[PRAAx] le (clocks (q*m) L p a b tp tn den) K) (hP : Γ ⊢[PRAAx] le (t+binaryLength (L*num 316)) p) :
    let Z := table q m K p a b tp tn den
    Γ ⊢[PRAAx] distanceBounded (rawHead L (q*m) K p a b tp tn den)
      (qmul (rawHead L q K p a b tp tn den) (maskProduct q m Z)) (cost m R) (unit t) := by
  intro Z
  let x := packet q m L K p a b tp tn den
  let y := chainData q m Z
  have all : Γ ⊢[PRAAx] edges sampleBody ChangedLevelPrimeProduct.chainBody errorBody factorRadius m x y R (unit t) := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh m) :: Γ.map Fm.shift
    have h₇ : Δ ⊢[PRAAx] le (num 7) (sh p) := by simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift.wk
    have hg' : Δ ⊢[PRAAx] gap (sh R) (sh a) (sh b) := by simpa only [Δ,sh,Fm.shift,Syn.shift,subst_gap] using hg.shift.wk
    have hl' : Δ ⊢[PRAAx] le (cutoff (sh R) (sh t)) (sh L) := by simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_cutoff] using hl.shift.wk
    have hK' : Δ ⊢[PRAAx] le (clocks (sh q*sh m) (sh L) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den)) (sh K) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,subst_clocks,PTm.subst_mul] using hK.shift.wk
    have hP' : Δ ⊢[PRAAx] le (sh t+binaryLength (sh L*num 316)) (sh p) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_add,subst_binaryLength,PTm.subst_mul,PTm.subst_num] using hP.shift.wk
    have field : inst2 errorBody i (sh R) = num 16*sh R+one := by simp [inst2,errorBody]
    have radius : inst2 factorRadius i (sh R) = num 4 := by simp [inst2,factorRadius]
    rw [field,radius]
    simpa only [Δ,sh,i,x,y,Z,Syn.shift,subst_packet,subst_chainData,subst_table,subst_unit] using
      edge_estimate (sh q) (sh m) (sh L) (sh K) (sh p) (sh a) (sh b) (sh tp) (sh tn) (sh den) (sh R) (sh t) i
        (Order.shift_one_le hq).wk (Order.shift_one_le hm).wk h₇ (Order.shift_one_le hb).wk (Order.shift_one_le hn).wk (Order.shift_one_le hr).wk hg' hl' hK' hP'
  have start := (sample_at (Γ := Γ) q m L K p a b tp tn den zero).eqTrans (change_level L K p a b tp tn den (level_start q m hm))
  have final := (sample_at (Γ := Γ) q m L K p a b tp tn den m).eqTrans (change_level L K p a b tp tn den (level_end q m hm))
  have prod := product_chain sampleBody ChangedLevelPrimeProduct.chainBody errorBody factorRadius m x y R (unit t) (unit_positive t)
    (canonical_congr start (sum_canonical body L (PrincipalPrimePrefix.data q K p a b tp tn den))) all
  exact distance_congr final (qmul_congr start (chain_product_reindex q m Z hq hm)) (.eqRefl _) (.eqRefl _) prod

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPrimeProduct
