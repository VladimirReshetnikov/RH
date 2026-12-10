import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinTop

/-!
# The node-source continuation with the germs of the rational model times a factor family

`ModelJoinTop` (section 5): the model charts are germs of `W = φ·s(s − 1)·Ψ(s)`, while the
continuation asks for germs of `Ω·W`, `Ω(s) = 2^(−ν)·2^(rs)/(φ·s(s − 1))`. Here the germ program is

  `productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H`

(`ModelJoinProduct`): the model chart times a factor germ `H(t,p,x)` of the same degree, truncated
to that degree. `H` is a free program of `(stage, demand, datum)`; it is meant to be the germ of
`Ω` in the chart of the stage. Notation of `AgreementChainModel`: `A = (N_u + N_t + M)·2F`
(`modelRadius`), `N = (N_u + N_t + M)·3F + L·e` (`modelCap`), separation `δ = e/F`.

* `model_radius_cap`: the cap of a model chart on `|ζ| ≤ ρ` with denominator one, for every
  `Aq ≥ N`, if `(U/V)·ρ ≤ e/(2F)`, `|m| ≤ U/V`;
* `factorStageBody`: the inputs of one stage, with the degrees `d` of `(t, D(t,k,x))` and
  `d' = ⌊k/5⌋ ∸ 1` of `(t+1, k)`. Model: the separations of `ctr(t,x)`, `ctr(t+1,x)`, the step, the
  cap `L` of the polynomial part about both centres, `N ≤ Ag`, `1 ≤ d`, `1 ≤ d'`,
  `A·2^(k+4+b) ≤ e·2^(d+1)` and `A·2^(k+4+b) ≤ e·J^(d'+1)`. Factor: the lengths of `H(t,p,x)`,
  `H(t+1,k,x)`, their caps `Ah` on `|ζ| ≤ 64`, their overlap with error `2^(−(k+3+b))`. Product:
  `2(Ag + Ah) ≤ 2^b`, the guards `d·Ag·Ah·2^(k+4) ≤ 2^(d+1)` and `d'·Ag·Ah·2^(k+4) ≤ 64^(d'+1)`,
  and `Ag·Ah + 1 ≤ cap(t,x)`;
* `factor_stage`: `factorStageBody` and the global hypotheses (`1 ≤ e, F, V`, `|residue| ≤ M`,
  `|m| ≤ U/V`, `(U/V)·64 ≤ e/(2F)`, `2 ≤ J`, `(U/V)·(1/8) ≤ e/(J·F)`) give
  `ModelJoinProduct.productStageBody`; the change of centre of the model charts is
  `ModelJoinSharp.sharp_overlap` (with `(U/V)·64 ≤ e/(2F)` one may take `J = 1024`);
* `factorPathInputs`, `product_path_of_factor`: the same at the stages `0 < t < T` of the schedule;
* `factor_final_germ`: the germ of the last stage, from the separations of `ctr(T,x)`, the cap `LT`
  of the polynomial part, `N ≤ Ag`, the length and the cap `Ah` on `|ζ| ≤ 8` of `H(T,P,x)`, a
  guard, and `Ag·Ah + 1 ≤ B`;
* `factor_join_contradiction`: **every formula follows from the hypotheses of
  `OffAxisTop.node_join_contradiction_germ` for this germ program, with `germsPos`, `hC₁`, `hC`,
  `hcan`, `germ` replaced by `factorPathInputs` and the hypotheses of the last stage.**

Not proved here (the complete list of hypotheses of `factor_join_contradiction`):
(i) `srcF`, `srcG`, `clock`, `unitAtNodes`, `scalar`, unchanged;
(ii, model and factor) `he`, `hF`, `hV`, `hres`, `hm`, `reach` (`(U/V)·64 ≤ e/(2F)`), `hJ`,
`reachJ`; `path`
(`factorPathInputs`: everything listed in `factorStageBody`, at every stage `0 < t < T`); at the
last stage `farT`, `capPT`, `hAg` (`N ≤ Ag`), `hHT`, `wHT` (length and cap on `|ζ| ≤ 8` of the
factor germ), `guardT`, `hB`;
(ii, start) `overlap`: the truncated product of the stage one against the Taylor polynomial of the
stage-zero window;
(iv) `hc`, `test`; (v) `hu`, `hv`, `hw`, `final`, `room`, `hT`, `margin`, `hc1`.
No factor family `H` is constructed here: the lengths, caps and overlaps of the germ of `Ω` are
hypotheses, and so is the identification of the function continued by the window with `Ω·W`
(it enters only through `overlap`).
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinFactor

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded subst_bounded)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderLaplaceCoefficientBuffer (buffer)
open PrimeRemainderCenterName (source)
open SignedGammaWindowSelection.Grid (scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleWindow (windowProgram)
open ActualScheduleFamily (stageGrid)
open MomentCapsSchedule (capLength)
open NearRowsBlockGrid (blockOrder lift liftInputs)
open NearRowsCofinal (guardRows)
open FinitePolePilotBox (phaseBounds)
open FinitePolePilotChain (diskCap)
open FinitePolePilotTransfer (chartOverlap)
open ChartRecentringGuard (constantCap capAt lengthSum)
open SlackScheduleProgram (slackOffset)
open SlackScheduleStage (kernelRoom)
open ContinuationAssembly (contDemand)
open NodeSourceWindow (fixedGrid)
open NodeJoinMass (nodeJoinStage nodeJoinWeight nodeJoinArgument nodeNorm)
open NodeJoinTop (nodeWindow nodeStageOne)
open ScalarElevenCofinal (scalarAtCutoff11)
open OffAxisTest (germTest)
open ChartDictionaryAffine (centreCap)
open WeightedContourTables (polyTable)
open WeightedContourNode (residue subst_residue)
open ModelGermChart (modelChart model_chart_length model_chart_cap)
open AgreementChainModel (centreApart modelCap modelRadius modelProgram model_program_at disk_cap_mono)
open ModelJoinSharp (sharp_overlap)
open AnchorGermProduct (truncatedProduct product_length)
open ModelJoinGerms (germ_join_contradiction)
open ModelJoinProduct (productProgram product_program_at productStageBody productPathInputs
  product_wide_on_schedule product_final_germ)
open ModelJoinTop (final_degree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The model factor -/

/-- **The cap of a model chart on `|ζ| ≤ ρ`, with denominator one.** -/
theorem model_radius_cap (K rb κ f r0 Ru Rt c m d e F M L U V ρ Aq : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hd : Γ ⊢[PRAAx] le one d)
    (hV : Γ ⊢[PRAAx] le one V) (far : Γ ⊢[PRAAx] centreApart rb Ru Rt c e F)
    (hres : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (capP : Γ ⊢[PRAAx] centreCap (polyTable K rb κ f r0) c e (two*F) L one)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*one)))
    (hA : Γ ⊢[PRAAx] le (modelCap Ru Rt e F M L) Aq) :
    Γ ⊢[PRAAx] diskCap (modelChart K rb κ f r0 Ru Rt c m d) ρ one Aq one :=
  disk_cap_mono _ _ _ (modelCap Ru Rt e F M L) e Aq one he (le_refl one)
    (le_trans (mul_le_mul_right one hA) (mul_le_mul_left Aq he))
    (model_chart_cap K rb κ f r0 Ru Rt c m d e F M L U V ρ one he hF hd hV (le_refl one)
      far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ hres capP hm reach)

/-- `(U/V)·64 ≤ e/(2F)` gives `(U/V)·(3/4) ≤ e/(2F)`. -/
theorem reach_chain (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)) :=
  le_trans (le_of_eq_add (d := U*num 61*(two*F)) (by ipra_ring))
    (le_trans reach (le_of_eq_add (d := e*(V*num 3)) (by ipra_ring)))

/-- `(U/V)·64 ≤ e/(2F)` gives `(U/V)·8 ≤ e/(2F)`. -/
theorem reach_final (U V e F : PTm n) (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one))) :
    Γ ⊢[PRAAx] le (U*num 8*(two*F)) (e*(V*one)) :=
  le_trans (le_of_eq_add (d := U*num 56*(two*F)) (by ipra_ring)) reach

/-! ### One stage -/

/-- The inputs of one stage for the model charts along the path `ctr` and a factor family `H`,
for the demand `k` of the stage `t+1` and `p = D(t,k,x)`. -/
def factorStageBody (K rb κ f r0 Ru Rt m : PTm 1) (ctr : PTm 2) (H : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M L J Ag Ah b t k x : PTm n) : Fm PTm n :=
  -- the model
  (centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr t x) e F ⋏
    centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr (succ t) x) e F ⋏
    (qadd (inst2 ctr t x) (qmul (inst1 m x) LogDerivGermOverlap.half) ≐ inst2 ctr (succ t) x) ⋏
    centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x)) (inst2 ctr t x)
      e (two*F) L one ⋏
    centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
      (inst2 ctr (succ t) x) e (two*F) L one ⋏
    le (modelCap (inst1 Ru x) (inst1 Rt x) e F M L) Ag ⋏
    (le one (inst3 degreeProgram t (ap3 D t k x) x) ⋏
      le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (k+two)+b)))
        (e*unit (succ (inst3 degreeProgram t (ap3 D t k x) x)))) ⋏
    (le one (inst3 degreeProgram (succ t) k x) ⋏
      le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (succ (k+two)+b)))
        (e*pw J (succ (inst3 degreeProgram (succ t) k x))))) ⋏
  -- the factor
  ((length (inst3 H t (ap3 D t k x) x) ≐ succ (inst3 degreeProgram t (ap3 D t k x) x)) ⋏
    (length (inst3 H (succ t) k x) ≐ succ (inst3 degreeProgram (succ t) k x)) ⋏
    diskCap (inst3 H t (ap3 D t k x) x) (num 64) one Ah one ⋏
    diskCap (inst3 H (succ t) k x) (num 64) one Ah one ⋏
    chartOverlap (inst3 H (succ t) k x) (inst3 H t (ap3 D t k x) x) (succ (k+two)+b)) ⋏
  -- the product
  (le (two*(Ag+Ah)) (unit b) ⋏
    le (monus (inst3 degreeProgram t (ap3 D t k x) x+inst3 degreeProgram t (ap3 D t k x) x)
        (inst3 degreeProgram t (ap3 D t k x) x)*(Ag*Ah)*unit (succ (succ (k+two))))
      ((one*one)*unit (succ (inst3 degreeProgram t (ap3 D t k x) x))) ⋏
    le (monus (inst3 degreeProgram (succ t) k x+inst3 degreeProgram (succ t) k x)
        (inst3 degreeProgram (succ t) k x)*(Ag*Ah)*unit (succ (succ (k+two))))
      ((one*one)*pw (num 64) (succ (inst3 degreeProgram (succ t) k x))) ⋏
    le (Ag*Ah+one) (inst2 cap t x))

/-- **The stage inputs of the product from those of the model and of the factor.** -/
theorem factor_stage (K rb κ f r0 Ru Rt m : PTm 1) (ctr : PTm 2) (H : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M L U V J Ag Ah b t k x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (body : Γ ⊢[PRAAx] factorStageBody K rb κ f r0 Ru Rt m ctr H cap D e F M L J Ag Ah b t k x) :
    Γ ⊢[PRAAx] productStageBody (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H cap D Ag Ah b t k x := by
  have mdl := body.andE₁
  have fac := body.andE₂.andE₁
  have prd := body.andE₂.andE₂
  have far := mdl.andE₁
  have far' := mdl.andE₂.andE₁
  have hstep := mdl.andE₂.andE₂.andE₁
  have capP := mdl.andE₂.andE₂.andE₂.andE₁
  have capP' := mdl.andE₂.andE₂.andE₂.andE₂.andE₁
  have hA := mdl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have deg := mdl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have deg' := mdl.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have lG : Γ ⊢[PRAAx] length (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) t (ap3 D t k x) x) ≐
      succ (inst3 degreeProgram t (ap3 D t k x) x) := by
    rw [model_program_at]
    exact model_chart_length _ _ _ _ _ _ _ _ _ _
  have lG' : Γ ⊢[PRAAx] length (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) (succ t) k x) ≐
      succ (inst3 degreeProgram (succ t) k x) := by
    rw [model_program_at]
    exact model_chart_length _ _ _ _ _ _ _ _ _ _
  have wG : Γ ⊢[PRAAx] diskCap (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) t (ap3 D t k x) x)
      (num 64) one Ag one := by
    rw [model_program_at]
    exact model_radius_cap _ _ _ _ _ _ _ _ _ _ e F M L U V (num 64) Ag he hF deg.andE₁ hV far hres capP hm
      reach hA
  have wG' : Γ ⊢[PRAAx] diskCap (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) (succ t) k x)
      (num 64) one Ag one := by
    rw [model_program_at]
    exact model_radius_cap _ _ _ _ _ _ _ _ _ _ e F M L U V (num 64) Ag he hF deg'.andE₁ hV far' hres capP' hm
      reach hA
  have ovG : Γ ⊢[PRAAx] chartOverlap (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) (succ t) k x)
      (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) t (ap3 D t k x) x) (succ (k+two)+b) := by
    rw [model_program_at, model_program_at]
    exact sharp_overlap _ _ _ _ _ _ _ _ _ _ _ _ e F M U V J (succ (k+two)+b) he hF hJ deg.andE₁ deg'.andE₁ hV
      far.andE₁ far.andE₂.andE₁ far.andE₂.andE₂ far'.andE₁ far'.andE₂.andE₁ far'.andE₂.andE₂ hres hstep hm
      (reach_chain U V e F reach) reachJ deg.andE₂ deg'.andE₂
  unfold productStageBody
  exact .andI (.andI lG (.andI fac.andE₁ (.andI lG' fac.andE₂.andE₁)))
    (.andI (.andI wG (.andI fac.andE₂.andE₂.andE₁ (.andI wG' fac.andE₂.andE₂.andE₂.andE₁)))
      (.andI (.andI prd.andE₁ (.andI ovG fac.andE₂.andE₂.andE₂.andE₂)) prd.andE₂))

/-! ### The positive stages of the schedule -/

/-- The inputs of the model and of the factor at every stage `0 < t < T` of the backward schedule. -/
def factorPathInputs (K rb κ f r0 Ru Rt m : PTm 1) (ctr : PTm 2) (H : PTm 3) (cap : PTm 2) (D : PR 3)
    (e F M L J Ag Ah b T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    factorStageBody K rb κ f r0 Ru Rt m ctr H cap D (Syn.shift e) (Syn.shift F) (Syn.shift M) (Syn.shift L)
      (Syn.shift J) (Syn.shift Ag) (Syn.shift Ah) (Syn.shift b) (var 0)
      (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x)) (Syn.shift x))

/-- **The inputs of the product on the schedule from those of the model and of the factor.** -/
theorem product_path_of_factor (K rb κ f r0 Ru Rt m : PTm 1) (ctr : PTm 2) (H : PTm 3) (cap : PTm 2)
    (D : PR 3) (e F M L U V J Ag Ah b T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (path : Γ ⊢[PRAAx] factorPathInputs K rb κ f r0 Ru Rt m ctr H cap D e F M L J Ag Ah b T P x) :
    Γ ⊢[PRAAx] productPathInputs (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H cap D Ag Ah b T P x := by
  unfold productPathInputs
  ipra_enter [hlt, hpos] with [he, hF, hV, hres, hm, reach, hJ, reachJ] using [subst_bounded,
    subst_residue, subst_inst1, PTm.subst_num]
  exact factor_stage K rb κ f r0 Ru Rt m ctr H cap D (Syn.shift e) (Syn.shift F) (Syn.shift M)
    (Syn.shift L) (Syn.shift U) (Syn.shift V) (Syn.shift J) (Syn.shift Ag) (Syn.shift Ah) (Syn.shift b)
    (var 0) _ (Syn.shift x) he hF hV hres hm reach hJ reachJ ((path.allOpen.wk.wk.impE hlt).impE hpos)

/-! ### The last stage -/

/-- **The germ of the last stage** for the model chart at `ctr(T,x)` times the factor germ. -/
theorem factor_final_germ (K rb κ f r0 Ru Rt m : PTm 1) (ctr : PTm 2) (H : PTm 3)
    (e F M LT U V Ag Ah eT B T P x : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) M one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (farT : Γ ⊢[PRAAx] centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr T x) e F)
    (capPT : Γ ⊢[PRAAx] centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
      (inst2 ctr T x) e (two*F) LT one)
    (hd : Γ ⊢[PRAAx] le one (inst3 degreeProgram T P x))
    (hAg : Γ ⊢[PRAAx] le (modelCap (inst1 Ru x) (inst1 Rt x) e F M LT) Ag)
    (hHT : Γ ⊢[PRAAx] length (inst3 H T P x) ≐ succ (inst3 degreeProgram T P x))
    (wHT : Γ ⊢[PRAAx] diskCap (inst3 H T P x) (num 8) one Ah one)
    (guardT : Γ ⊢[PRAAx] le (monus (inst3 degreeProgram T P x+inst3 degreeProgram T P x)
        (inst3 degreeProgram T P x)*(Ag*Ah)*unit eT) ((one*one)*unit (succ (inst3 degreeProgram T P x))))
    (hB : Γ ⊢[PRAAx] le (Ag*Ah+one) B) :
    Γ ⊢[PRAAx]
      (length (inst3 (productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H) T P x) ≐
        succ (inst3 degreeProgram T P x)) ⋏
      canonicalCoefficients (inst3 (productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H) T P x)
        (inst3 degreeProgram T P x) (succ (inst3 degreeProgram T P x)) ⋏
      diskCap (inst3 (productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H) T P x)
        (num 4) one B one := by
  have lG : Γ ⊢[PRAAx] length (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) T P x) ≐
      succ (inst3 degreeProgram T P x) := by
    rw [model_program_at]
    exact model_chart_length _ _ _ _ _ _ _ _ _ _
  have wG : Γ ⊢[PRAAx] diskCap (inst3 (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) T P x)
      (num 8) one Ag one := by
    rw [model_program_at]
    exact model_radius_cap _ _ _ _ _ _ _ _ _ _ e F M LT U V (num 8) Ag he hF hd hV farT hres capPT hm
      (reach_final U V e F reach) hAg
  exact product_final_germ _ H T P x B Ag Ah eT lG hHT wG wHT guardT hB

/-! ### The endpoint -/

/-- **The node-source continuation with the germs of the rational model times a factor family.**
The hypotheses of `OffAxisTop.node_join_contradiction_germ` for the germ program
`productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H`, with `germsPos`, `hC₁`,
`hC`, `hcan`, `germ` replaced by the inputs of the model and of the factor. -/
theorem factor_join_contradiction (g : Grid) (s₀ : Inputs) (M c T P : PTm 1) (phase : PTm 2)
    (K rb κ f r0 Ru Rt m : PTm 1) (ctr : PTm 2) (H : PTm 3)
    (x B Q z e F Mr L LT U V J Ag Ah b eT : PTm n) (φ : Fm PTm n)
    -- (i) the node source
    (srcF : Γ ⊢[PRAAx] source (scalarAt s₀.leftModulus x) (scalarAt s₀.twist x))
    (srcG : Γ ⊢[PRAAx] source (scalarAt s₀.rightModulus x) (scalarAt s₀.twist x))
    (clock : Γ ⊢[PRAAx] le (scalarAt g.gridClock x) (scalarAt s₀.logMin x))
    (unitAtNodes : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (le one M) (nodeWindow g s₀ c T P x) x)
    (scalar : Γ ⊢[PRAAx] guardRows (fixedGrid g s₀) (scalarAtCutoff11 (liftInputs s₀) (lift (blockOrder g)) M)
      (nodeWindow g s₀ c T P x) x)
    -- (ii) the model and the factor along the path
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hres : Γ ⊢[PRAAx] bounded (residue (inst1 K x) (inst1 rb x) (inst1 f x) (inst1 r0 x)) Mr one)
    (hm : Γ ⊢[PRAAx] bounded (inst1 m x) U V)
    (reach : Γ ⊢[PRAAx] le (U*num 64*(two*F)) (e*(V*one)))
    (hJ : Γ ⊢[PRAAx] le two J) (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (path : Γ ⊢[PRAAx] factorPathInputs K rb κ f r0 Ru Rt m ctr H (constantCap c) (contDemand g c) e F Mr L J
      Ag Ah b (scalarAt T x) (scalarAt P x) x)
    -- (ii) the last stage
    (farT : Γ ⊢[PRAAx] centreApart (inst1 rb x) (inst1 Ru x) (inst1 Rt x) (inst2 ctr (scalarAt T x) x) e F)
    (capPT : Γ ⊢[PRAAx] centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
      (inst2 ctr (scalarAt T x) x) e (two*F) LT one)
    (hAg : Γ ⊢[PRAAx] le (modelCap (inst1 Ru x) (inst1 Rt x) e F Mr LT) Ag)
    (hHT : Γ ⊢[PRAAx] length (inst3 H (scalarAt T x) (scalarAt P x) x) ≐
      succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))
    (wHT : Γ ⊢[PRAAx] diskCap (inst3 H (scalarAt T x) (scalarAt P x) x) (num 8) one Ah one)
    (guardT : Γ ⊢[PRAAx] le
      (monus (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x+inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)
        (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)*(Ag*Ah)*unit eT)
      ((one*one)*unit (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x))))
    (hB : Γ ⊢[PRAAx] le (Ag*Ah+one) B)
    -- (ii) the starting agreement: the truncated product of the stage one against the stage-zero window
    (overlap : Γ ⊢[PRAAx] chartOverlap
      (truncatedProduct
        (modelChart (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x) (inst1 Ru x) (inst1 Rt x)
          (inst2 ctr (succ zero) x) (inst1 m x) (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
        (inst3 H (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x)
        (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x))
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two))
    -- (iv) the phases and the off-axis test
    (hc : Γ ⊢[PRAAx] phaseBounds phase
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (pairT (scalarAt T x) x))
    (test : Γ ⊢[PRAAx] germTest phase (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
      (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) (scalarAt T x) (scalarAt P x) x)
      (succ (inst3 degreeProgram (scalarAt T x) (scalarAt P x) x)) (pairT (scalarAt T x) x) Q z B)
    -- (v) the remaining guards
    (hu : Γ ⊢[PRAAx] le one (scalarAt g.shiftNumerator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (final : Γ ⊢[PRAAx] le (num 5*(num 52+num 4*lengthSum (capAt c x)+slackOffset (stageGrid g) (capLength c) x))
      (scalarAt P x))
    (room : Γ ⊢[PRAAx] kernelRoom g (scalarAt T x) x)
    (hT : Γ ⊢[PRAAx] lt zero (scalarAt T x))
    (margin : Γ ⊢[PRAAx] le (two*(num 32*scalarAt g.shiftNumerator x+two)*scalarAt g.kernelDenominator x)
      (scalarAt g.kernelNumerator x))
    (hc1 : Γ ⊢[PRAAx] le one (inst2 (constantCap c) zero x)) :
    Γ ⊢[PRAAx] φ := by
  have hP10 : Γ ⊢[PRAAx] le (num 10) (scalarAt P x) := by ipra_le! with [final]
  have fin := factor_final_germ K rb κ f r0 Ru Rt m ctr H e F Mr LT U V Ag Ah eT B (scalarAt T x) (scalarAt P x) x
    he hF hV hres hm reach farT capPT (final_degree _ _ _ hP10) hAg hHT wHT guardT hB
  have hC₁ : Γ ⊢[PRAAx] length
      (inst3 (productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H) (succ zero)
        (nodeStageOne g c T P x) x) ≐
      succ (inst3 degreeProgram (succ zero) (nodeStageOne g c T P x) x) := by
    rw [product_program_at]
    exact product_length _ _ _ _ _
  have ov : Γ ⊢[PRAAx] chartOverlap
      (inst3 (productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H) (succ zero)
        (nodeStageOne g c T P x) x)
      (buffer (nodeJoinWeight (nodeNorm g s₀) g s₀ c T P) (nodeJoinArgument g s₀ c T P)
        (inst3 degreeProgram zero (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (inst3 (windowProgram (nodeJoinStage g s₀ c T P) (constantCap c)) zero
          (ap3 (contDemand g c) zero (nodeStageOne g c T P x) x) x)
        (pairT zero x)) (nodeStageOne g c T P x+two) := by
    rw [product_program_at, model_program_at]
    exact overlap
  exact germ_join_contradiction g s₀ M c T P phase
    (productProgram (modelProgram K rb κ f r0 Ru Rt m ctr degreeProgram) H) x B Q z φ srcF srcG clock
    unitAtNodes scalar
    (product_wide_on_schedule _ H (constantCap c) (contDemand g c) Ag Ah b (scalarAt T x) (scalarAt P x) x
      (product_path_of_factor K rb κ f r0 Ru Rt m ctr H (constantCap c) (contDemand g c) e F Mr L U V J Ag Ah b
        (scalarAt T x) (scalarAt P x) x he hF hV hres hm reach hJ reachJ path))
    hC₁ ov fin.andE₁ fin.andE₂.andE₁ fin.andE₂.andE₂ hc test hu hv hw final room hT margin hc1

#print axioms factor_stage
#print axioms product_path_of_factor
#print axioms factor_final_germ
#print axioms factor_join_contradiction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ModelJoinFactor
