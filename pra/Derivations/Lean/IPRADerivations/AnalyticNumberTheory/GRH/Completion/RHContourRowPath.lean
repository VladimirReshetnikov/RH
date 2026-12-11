import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourChartStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRowCode
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.SpecializeTactic

/-! Iteration along a path whose steps may turn. The observation is
a bounded test on the coefficients of the two charts, so induction
uses a quantifier-free formula. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRowPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AgreementChainModel (centreApart modelRadius modelCap)
open ChartDictionaryAffine (chartTable centreCap)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded)
open ModelGermChart (modelChart)
open RHContourChartStep (rows step subst_centreApart)
open RHContourRowCode (read test clock clock_step clock_final)
open WeightedContourNode (residue)
open WeightedContourTables (polyTable)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def stage (P N K rb κ f r0 Ru Rt c c' m t F M L B k : PTm n) : Fm PTm n :=
  bounded t one (num 4) ⋏ (qadd c (qmul m t) ≐ c') ⋏
  centreApart rb Ru Rt c one F ⋏ centreApart rb Ru Rt c' one F ⋏
  centreCap (polyTable K rb κ f r0) c one (two*F) L one ⋏
  centreCap P c one (two*F) B one ⋏
  le (modelRadius Ru Rt F M*unit (k+two)) (one*unit (succ N))

ipra_subst stage [modelRadius]

def precision (Ru Rt F M L B N T p i : PTm n) :=
  clock T p (B+modelCap Ru Rt one F M L) N i

ipra_subst precision [modelCap]

def path (C v : PTm 2) (x P N K rb κ f r0 Ru Rt m F M L B T p : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶
    stage (Syn.shift P) (Syn.shift N) (Syn.shift K) (Syn.shift rb) (Syn.shift κ)
      (Syn.shift f) (Syn.shift r0) (Syn.shift Ru) (Syn.shift Rt)
      (inst2 C (var 0) (Syn.shift x)) (inst2 C (succ (var 0)) (Syn.shift x)) (Syn.shift m)
      (inst2 v (var 0) (Syn.shift x)) (Syn.shift F) (Syn.shift M) (Syn.shift L) (Syn.shift B)
      (precision (Syn.shift Ru) (Syn.shift Rt) (Syn.shift F) (Syn.shift M) (Syn.shift L)
        (Syn.shift B) (Syn.shift N) (Syn.shift T) (Syn.shift p) (succ (var 0))))

ipra_subst path [Syn.shift_subst,Syn.subst_shift]

def state (C : PTm 2) (x P N K rb κ f r0 Ru Rt m F M L B T p i : PTm n) :=
  let c := inst2 C i x
  test (chartTable P N c m) (modelChart K rb κ f r0 Ru Rt c m N)
    N (precision Ru Rt F M L B N T p i)

ipra_subst state

theorem walk (C v : PTm 2) (x P N K rb κ f r0 Ru Rt m F M L B T p i : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N) (hm : Γ ⊢[PRAAx] bounded m one (two*F))
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (route : Γ ⊢[PRAAx] path C v x P N K rb κ f r0 Ru Rt m F M L B T p)
    (start : Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (inst2 C zero x) m
      (precision Ru Rt F M L B N T p zero))
    (hi : Γ ⊢[PRAAx] le i T) :
    Γ ⊢[PRAAx] state C x P N K rb κ f r0 Ru Rt m F M L B T p i ≐ one := by
  ipra_induct_upto i
  · exact (read _ _ _ _).iffMpr start
  · ipra_step [ih,hlt] with [hi,hF,hN,hP,hm,res,route]
    have live := lt_of_lt_of_le hlt hi
    ipra_specialize route at (var 0) as current with [live] using [path]
    unfold stage at current
    ipra_rcases current as ⟨ht,move,far,next,poly,cap,degree⟩
    dsimp only [state] at ih ⊢
    ipra_scope j sh _
    have paid := le_congr (.eqRefl _) (clock_step (sh T) (sh p)
      (sh B+modelCap (sh Ru) (sh Rt) one (sh F) (sh M) (sh L)) (sh N) j live).eqSymm (le_refl _)
    exact (read _ _ _ _).iffMpr (step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      hF hN hP hm ht move far next res poly cap paid degree ((read _ _ _ _).iffMp ih))

/-- The coefficient observation at the last centre at the requested precision. -/
theorem finish (C v : PTm 2) (x P N K rb κ f r0 Ru Rt m F M L B T p : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (hN : Γ ⊢[PRAAx] le one N)
    (hP : Γ ⊢[PRAAx] length P ≐ succ N) (hm : Γ ⊢[PRAAx] bounded m one (two*F))
    (res : Γ ⊢[PRAAx] bounded (residue K rb f r0) M one)
    (route : Γ ⊢[PRAAx] path C v x P N K rb κ f r0 Ru Rt m F M L B T p)
    (start : Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (inst2 C zero x) m
      (precision Ru Rt F M L B N T p zero)) :
    Γ ⊢[PRAAx] rows P N K rb κ f r0 Ru Rt (inst2 C T x) m p := by
  have last := walk C v x P N K rb κ f r0 Ru Rt m F M L B T p T hF hN hP hm res route start (le_refl _)
  have eq : Γ ⊢[PRAAx] precision Ru Rt F M L B N T p T ≐ p := clock_final _ _ _ _
  dsimp only [state] at last
  exact (read _ _ _ _).iffMp (by ipra_transport last with [eq])

#print axioms walk
#print axioms finish

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRowPath
