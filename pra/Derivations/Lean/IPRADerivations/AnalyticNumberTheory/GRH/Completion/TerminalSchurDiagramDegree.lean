import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchComputedChain

/-! The actual Schur diagram contributes at most `2a` boxes per row.
Consequently the degree term divided by the original growth rate `a+1`
costs at most twice the number of rows. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurDiagramDegree

open_ipra
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight subst_offWeight)
open TerminalGainCofinalSource (data)
open TerminalGainArchDiagramPrograms (rows input read subst_input)
open TerminalGainArchLiftDiagrams (half_gap_paid)
open TerminalGainArchRowReserve (finalRank)
open private head_and_middle_cost from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLiftDiagrams
open private byType from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchDiagramPrograms
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem row (excess heavy : Bool) (i τ j m k r x b w : PTm n)
    (hx : Γ ⊢[PRAAx] le two x) (hr : Γ ⊢[PRAAx] le (num 4) r) (hm : Γ ⊢[PRAAx] le m r)
    (hj : Γ ⊢[PRAAx] le j m) (hw : Γ ⊢[PRAAx] le w b)
    (hg : Γ ⊢[PRAAx] le (pw r (num 8)*pw r (num 8)) b) :
    let a := x*b
    Γ ⊢[PRAAx] le (inst2 (rows excess heavy) i (pairT τ (pairT j (input k r a b w)))) (two*a) := by
  intro a
  let a₀ := byType excess a zero
  let w₀ := byType heavy b w
  let g := pw r (num 8)*pw r (num 8)
  have first : Γ ⊢[PRAAx] le a₀ a := by cases excess <;> first | exact zero_le _ | exact le_refl _
  have weight : Γ ⊢[PRAAx] le w₀ b := by cases heavy <;> first | exact hw | exact le_refl _
  have headPrice := le_congr (.eqRefl _) (one_mul a) (Common.mul_le_mul (Common.eqb_le_one i zero) first)
  have base := head_and_middle_cost k r a₀ w₀ m j i hj (half_gap_paid m r hr hm)
  refine le_congr (read excess heavy i τ j k r a b w).eqSymm (.eqRefl _) (le_trans base ?_)
  ipra_le! with [headPrice,weight,hg,mul_le_mul_right b hx] using [a,g]

variable {Δ : List (Fm PTm 1)}

/-- The degree of the entire row program at a single place, with the
original lift rate `a+1` still visible in the second bound. -/
theorem cofinal (excess heavy : Bool) (s : Inputs) (x t B P j τ : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hj : Δ ⊢[PRAAx] le j (data s x t B P).lifts) :
    let z := data s x t B P
    let a := x*z.base
    let k := z.rank
    let r := auxiliaryRank x
    let N := finalRank k j r
    let y := pairT τ (pairT j (input k r a z.base (offWeight x z.far z.base)))
    let D := ap2 (sumF (rows excess heavy)) N y
    Δ ⊢[PRAAx] le D (two*a*N) ⋏ le D ((two*N)*succ a) := by
  intro z a k r N y D
  let b := z.base
  let w := offWeight x z.far b
  let m := z.lifts
  let g := pw r (num 8)*pw r (num 8)
  let T := finalRank k m r
  ipra_rcases TerminalGainArchRowReserve.geometry s x t B P srcF srcG large hB as ⟨hx,hr,hm,kEnd,bLarge,hw,_,rMin⟩
  have rLarge := le_trans (le_base_pw (show Δ ⊢[PRAAx] le one (num 5) by ipra_le!)) rMin
  have r₄ : Δ ⊢[PRAAx] le (num 4) r := le_trans hx rLarge
  have cap := size x m r k hx hr hm kEnd
  have mr := le_trans cap.andE₁ rLarge
  have hk : Δ ⊢[PRAAx] le one k :=
    Common.one_le_monus_of_lt m (succ r) (le_congr (succ_eq_add_one _).eqSymm (succ_eq_add_one _).eqSymm
      (add_le_add_right one mr))
  have t₁ := le_trans hk (le_add_right k (m*(num 5*r+one)))
  have gap : Δ ⊢[PRAAx] le g b :=
    le_trans (le_congr (one_mul g) (.eqRefl (T*g)) (mul_le_mul_right g t₁)) (le_trans cap.andE₂ bLarge)
  have hx₂ : Δ ⊢[PRAAx] le two x := le_trans (by ipra_le!) hx
  have total : Δ ⊢[PRAAx] le D (N*(two*a)) := by
    apply sum_le_uniform_bound
    ipra_enter [_inside] with [hx₂,r₄,mr,hj,hw,gap] using [a,y,N,b,m,w,g,subst_input,subst_offWeight,subst_ap2,TerminalGainArchChain.subst_finalRank]
    exact row excess heavy (var 0) (Syn.shift τ) (Syn.shift j) (Syn.shift m) (Syn.shift k) (Syn.shift r)
      (Syn.shift x) (Syn.shift b) (offWeight (Syn.shift x) (Syn.shift z.far) (Syn.shift b)) hx₂ r₄ mr hj hw gap
  have first := le_congr (.eqRefl D) (mul_comm N (two*a)) total
  exact .andI first (le_trans first (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left (two*N) (le_succ_self a))))

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurDiagramDegree
