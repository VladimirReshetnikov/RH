import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelTargetPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicSourceCap
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCofinalPrincipalLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalSource
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.DyadicLogLower
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.PsiModulus
import IPRADerivations.AnalyticNumberTheory.Sieve.Weights.SieveWeightFacts
import IPRADerivations.Foundations.PowerTactics

/-! # The cyclic source cap at the cofinal conductor

Take the conductor times the twist as the short basis height and
x times the base as the box allowance for each colour. The conductor,
twist, rank and place count are all at most the far cutoff N. Hence the
short basis constant costs at most N^7, independently of the column
selection and of the chosen level prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCyclicSourceCap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CenteredGeometricPrimeModelGuard (totient_positive)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GaussianRationalSyntheticBounds (natCode)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor fixed_scale_separation totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal field_count_fits)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open RationalCyclicAction (bound)
open RationalLogarithmRate (under)
open RationalSupMetric (numeratorOf denominatorOf)
open SpreadColumnBasis (sourceBase sourceBound)
open TerminalGainCofinalSource (data geometry placeCount_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.DyadicLogLower (log_lower)

variable {Γ : List (Fm PTm 1)}

private theorem rank_fit (x m r : PTm 1) (hx : Γ ⊢[PRAAx] le (num 4) x)
    (hm : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (lo : Γ ⊢[PRAAx] le (pw x (num 5)) r)
    (hi : Γ ⊢[PRAAx] le r (num 3*pw x (num 5))) :
    Γ ⊢[PRAAx] le one (monus (succ r) m) ⋏ le (monus (succ r) m) (pw x (num 6)) := by
  have h₁ := le_trans (Common.one_le_succ (num 3)) hx
  have mr := le_trans (Common.le_of_sq_le (le_trans hm (mul_le_mul_right x hx)))
    (le_trans (le_base_pw (Common.one_le_succ (num 4))) lo)
  have x₅ := pw_one_le (Γ := Γ) h₁ (num 5)
  have hi' : Γ ⊢[PRAAx] le (succ r) (pw x (num 6)) := by
    ipra_rw [pw_succ x (num 5)]
    ipra_le sl hi + sl x₅ + 𝔞 (pw x (num 5))*sl hx
  exact .andI (by ipra_le sl mr + sl (Common.le_add_monus (succ r) m))
    (le_trans (Common.monus_le_self _ _) hi')

theorem source_fit (s : Inputs) (x t B p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    let H := z.conductor*z.twist
    let a := x*z.base
    let C := sourceBase z.rank z.placeCount H
    Γ ⊢[PRAAx] le one z.rank ⋏ le one z.placeCount ⋏ le one H ⋏
      le one a ⋏ le z.rank a ⋏ le one C ⋏ le C z.base := by
  intro z H a C
  let N := z.far
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  ipra_rcases fixed_scale_separation s x t B srcF srcG places hB as ⟨hx,near,far,_⟩
  ipra_rcases geometry s x t B p srcF srcG places hB as ⟨hx₄,hi,sq,_,_,_,_,lo⟩
  ipra_rcases rank_fit x (nearRank x) (auxiliaryRank x) hx₄ sq lo hi as ⟨hk,hk'⟩
  have kN : Γ ⊢[PRAAx] le z.rank N :=
    le_trans hk' (le_trans (pw_le_pw_exp hx (by ipra_le!)) near)
  have xN : Γ ⊢[PRAAx] le x N := le_trans (le_base_pw (Common.one_le_succ (num 999999))) near
  have npos := le_trans hx xN
  have Nb : Γ ⊢[PRAAx] le N z.base := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have ba : Γ ⊢[PRAAx] le z.base a :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right z.base hx)
  ipra_rcases cofinal_guards s x t (le_trans (le_add_right _ _) places)
    as ⟨_,_,_,_,ax,wide,_⟩
  have scale : Γ ⊢[PRAAx] le (atNear s x t).geometry.scale N :=
    le_trans (le_base_pw (Common.one_le_succ (num 2499))) (le_trans ax xN)
  have six : Γ ⊢[PRAAx] le (num 6) N := le_trans (by ipra_le!) (le_trans wide scale)
  have tN : Γ ⊢[PRAAx] le z.twist N :=
    le_trans (le_add_right _ _) (le_trans (field_count_fits s x t large) scale)
  have q := fixed_conductor s x t srcF srcG places
  have fN : Γ ⊢[PRAAx] le z.placeCount N :=
    le_trans (le_congr (.eqRefl _) (TerminalGainCofinalPlaces.fibre_read s.leftModulus x).eqSymm
      (mul_le_mul_left (totalPlaceCount x) (SieveWeightFacts.phi_le (Common.pos_of_one_le srcF.andE₁)))) q.andE₂
  have hf := placeCount_positive s x t B p srcF.andE₁
  have hh : Γ ⊢[PRAAx] le one H :=
    Common.one_le_mul _ _ q.andE₁ (le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁)
  have conductor : Γ ⊢[PRAAx] le z.conductor N := q.andE₂
  have small : Γ ⊢[PRAAx] le C (pw N (num 7)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul
      (Common.mul_le_mul six (Common.mul_le_mul conductor tN))
      (pw_le_pw two (Common.mul_le_mul fN kN)))
  have cap := le_trans small (le_trans (pw_le_pw_exp npos (by ipra_le!)) far)
  have ka := le_trans kN (le_trans Nb ba)
  have pos : Γ ⊢[PRAAx] le one C :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 5)) hh)
      (pw_one_le (Common.one_le_mul _ _ hf hk) two)
  exact .andI hk (.andI hf (.andI hh (.andI (le_trans hk ka) (.andI ka (.andI pos cap)))))

theorem cofinal (s : Inputs) (x t B p M L : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (hM : Γ ⊢[PRAAx] le one M)
    (horizon : Γ ⊢[PRAAx] le (M*succ (data s x t B p).base) L) :
    let z := data s x t B p
    let a := x*z.base
    let E := levelPower (fullCount s.leftModulus x)
    let q := bound (natCode (sourceBound z.rank z.placeCount (z.conductor*z.twist) a)) z.placeCount
    Γ ⊢[PRAAx] le (num 16*fact L) (logNum M (fact L) z.base) ⋏
      under (zabs (numeratorOf q)) (denominatorOf q) (E*fact L)
      (ZT.ofNat (num 13*E*z.placeCount*a*logNum M (fact L) z.base)) := by
  intro z a E q
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  ipra_rcases source_fit s x t B p srcF srcG large hB as ⟨_,_,_,ha,hk,pos,fit⟩
  ipra_rcases geometry s x t B p srcF srcG places hB as ⟨_,_,_,_,_,_,wide,_⟩
  have hq := (fixed_conductor s x t srcF srcG places).andE₁
  have he : Γ ⊢[PRAAx] le one E :=
    Common.one_le_mul _ _ Common.one_le_two (totient_positive z.conductor hq)
  have len := le_trans (mul_le_mul_left M (le_succ_self z.base))
    (le_trans horizon (PsiModulus.le_fact L))
  have price := log_lower M (fact L) z.base hM wide len
  refine .andI price ?_
  exact source_cap z.rank z.placeCount (z.conductor*z.twist) a a z.base M L E
    pos fit ha hk (le_refl a) hM horizon he price

#print axioms source_fit
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateCyclicSourceCap
