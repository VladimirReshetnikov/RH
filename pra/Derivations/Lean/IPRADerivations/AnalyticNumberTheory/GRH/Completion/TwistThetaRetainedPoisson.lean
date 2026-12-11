import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedPoissonFunded
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaEvenCofinalSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOddCofinalSchedule

/-! The fully funded compact Poisson comparison for the actual inducing
primitive packet, including both possible original parities. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoisson

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalHorner (positive_product)
open GeneratedExponentTables (count subst_count)
open RetainedPrimitivePacket (conductor primitiveOrdinal selected_induces subst_conductor)
open TwistThetaNativeParitySign (parityBit)
open TwistThetaOddReciprocalPayment (charge)
open TwistThetaOrdinaryOddSchedule (prefixLength prefix_guards snapshot snapshot_guards)
open TwistThetaOrdinaryOddSpatialNamed (numeratorSquare denominatorSquare)
open TwistThetaRetainedPoissonFunded (bits at_time_of_modes)
open TwistThetaRetainedPoissonInterval (atTime interval)
open TwistThetaRetainedSpatialFunding (observationFloor)
open TwistThetaRetainedPhaseFunding (phaseBits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def head (N t : PTm n) : PTm n :=
  let L := num 16
  succ (N+(num 16*(L*L)*unit t)+(num 48*pw L (num 4)*unit t))

private theorem head_funds (N t : PTm n) :
    let L := num 16
    let K := head N t
    Γ ⊢[PRAAx] le one K ⋏ le N K ⋏ le (num 16*(L*L)*unit t) K ⋏ le (num 48*pw L (num 4)*unit t) K := by
  intro L K
  let a := num 16*(L*L)*unit t
  let b := num 48*pw L (num 4)*unit t
  have toHead : Γ ⊢[PRAAx] le (N+a+b) K := le_succ_self _
  exact .andI (Common.one_le_succ _) (.andI
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) toHead))
    (.andI (le_trans (le_add_left _ _) (le_trans (le_add_right _ _) toHead))
      (le_trans (le_add_left _ _) toHead)))

/-- Both extended coefficient bounds and Gaussian observations are
computed after choosing the physical time. -/
theorem at_time (Q o s₀ d U V D z N S p q : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) d ≐ one)
    (hU : Γ ⊢[PRAAx] le one U) (hD : Γ ⊢[PRAAx] le one D) (time : Γ ⊢[PRAAx] le U V)
    (back : Γ ⊢[PRAAx] le V (num 16*((conductor Q o*d)*U))) :
    Γ ⊢[PRAAx] atTime Q o s₀ d (conductor Q o*d) U V D z N S p q := by
  let a := conductor Q o
  let b := primitiveOrdinal Q o
  let P := a*d
  let L : PTm n := num 16
  let t := bits P D
  let F := prefixLength P S t
  let K := head N t
  let R := observationFloor P K U (unit t) z
  let W := charge t F V z L
  let h := snapshot R W
  let E := phasePrecisionFloor (phaseBits a d K F t D)
  let floor := p+q+R
  let C := numeratorSquare h P U
  let B := denominatorSquare h V
  let j := parityBit a b
  have hP := positive_product _ _ (selected_induces Q o hQ ho).andE₁ (le_trans Common.one_le_two hp.andE₁)
  have hV := le_trans hU time
  have hL : Γ ⊢[PRAAx] le one L := by unfold L; ipra_le!
  have pFloor : Γ ⊢[PRAAx] le p floor := le_trans (le_add_right _ _) (le_add_right _ _)
  have qFloor : Γ ⊢[PRAAx] le q floor := le_trans (le_add_left _ _) (le_add_right _ _)
  have obs : Γ ⊢[PRAAx] le R floor := le_add_left _ _
  ipra_rcases prefix_guards P S t as ⟨hF, high, tail⟩
  ipra_rcases head_funds N t as ⟨hK, covers, evenHead, oddHead⟩
  ipra_rcases snapshot_guards R W as ⟨root, denom, sampled⟩
  have low : Γ ⊢[PRAAx] le N (P*K) :=
    le_trans covers (le_congr (one_mul K) (.eqRefl _) (mul_le_mul_right K hP))
  have hj : Γ ⊢[PRAAx] le j one := Common.eqb_le_one _ _
  ipra_rcases (lt_or_eq_of_le hj) as even | oddBit with
    [hQ,ho,hp,odd,class7,cop,hP,hU,hV,hD,time,back,hL,pFloor,qFloor,obs,hF,high,tail,
      hK,evenHead,oddHead,root,denom,sampled,low]
  · let J := P*TwistThetaEvenCofinalSchedule.blocks t P L F C B
    let A := TwistThetaEvenCofinalSchedule.accuracy t J B K floor W
    let m := TwistThetaPeriodizedCofinalModels.evaluationClock A J C B z
    let l := TwistThetaEvenCofinalSchedule.phase t A J C B z E
    have read : (lt j one) :: Γ ⊢[PRAAx] j ≐ zero :=
      le_antisymm (Order.le_of_lt_succ even) (zero_le _)
    have rows := TwistThetaEvenCofinalSchedule.fixed_rows P U V z t L F h K floor E
      hP hU time back hL hF hK tail evenHead denom sampled
    exact (at_time_of_modes false Q o s₀ d N S p q U V D z K F h m l
      hQ ho hp odd class7 cop read hU hV time hD hK low high
      (le_trans pFloor rows.andE₁) (le_trans qFloor rows.andE₁))
      back root (le_trans obs rows.andE₁) rows.andE₂.andE₁ rows.andE₂.andE₂
  · let J := P*TwistThetaOddMeshSchedule.blocks t C B (F+two*F*F*TwistThetaOddModeDecay.cap P L*unit t)
    let A := TwistThetaOddMeshSchedule.accuracy t J C B (TwistThetaOrdinaryOddSchedule.floor K floor W zero zero B J)
    let M := TwistThetaOddFejerFunding.panelFloor t A J C B
    let m := TwistThetaOddModeModels.evaluationClock M A J C B z
    let l := TwistThetaOddMeshSchedule.phase t A J C B z M E
    have rows := TwistThetaOddCofinalSchedule.fixed_rows P U V z t L F h K floor E
      hP hU time back hF hK tail oddHead denom sampled
    exact (at_time_of_modes true Q o s₀ d N S p q U V D z K F h m l
      hQ ho hp odd class7 cop oddBit hU hV time hD hK low high
      (le_trans pFloor rows.andE₁) (le_trans qFloor rows.andE₁))
      back root (le_trans obs rows.andE₁) rows.andE₂.andE₁ rows.andE₂.andE₂

theorem on_interval (Q o s₀ d V D z N S p q : PTm n)
    (hQ : Γ ⊢[PRAAx] Q ≐ succ (pred Q)) (ho : Γ ⊢[PRAAx] lt o (count Q))
    (hp : Γ ⊢[PRAAx] Primes.prime d) (odd : Γ ⊢[PRAAx] par d ≐ one) (class7 : Γ ⊢[PRAAx] rem d (num 8) ≐ num 7)
    (cop : Γ ⊢[PRAAx] gcd (conductor Q o) d ≐ one) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] interval Q o s₀ d (conductor Q o*d) V D z N S p q := by
  have copShift : Γ.map Fm.shift ⊢[PRAAx] gcd (conductor (Syn.shift Q) (Syn.shift o)) (Syn.shift d) ≐ one := by
    simpa only [Syn.shift, subst_conductor] using Gcd.shift_coprime cop
  unfold interval
  ipra_enter [hU,time,back] with [hQ,ho,hp,odd,class7,hD] using
    [subst_count, subst_conductor, AnalyticNumberTheory.Fermat.subst_prime, par, rem, subst_ap2]
  ipra_scope U sh Δ shifting [Q,o,s₀,d,V,D,z,N,S,p,q]
  exact at_time Q' o' s₀' d' U V' D' z' N' S' p' q' hQ ho hp odd class7 copShift.wk.wk.wk hU hD time back

#print axioms at_time
#print axioms on_interval

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedPoisson
