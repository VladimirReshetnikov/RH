import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.HarmonicLogarithmProduct
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.RationalPrimeProductHeight

/-! Read both products of the actual signed valuation table. The two
natural harmonic sums carry the same prime mask and factorial logarithm.
Neither positivity of the products nor a charge for rows outside the
support is required. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence_decode)
open FactorVector (f_pos subst_isP)
open Valuation (isP isP_01 prime_of_isP)
open RationalPrimeProductHeight (signedCap capNumerator capDenominator powerCaps
  numeratorProduct denominatorProduct subst_capNumerator subst_capDenominator)
open TerminalHarmonicRow (close covered)
open TerminalHarmonicProduct (mass product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def powerPair (T i m : PTm n) :=
  pairT (pw i (isP i*(m*(signedCap T i).pos))) (pred (pw i (isP i*(m*(signedCap T i).neg))))
ipra_subst powerPair [subst_isP, signedCap]

private theorem at_prime (T C m i : PTm n) (hi : Γ ⊢[PRAAx] lt i C) :
    Γ ⊢[PRAAx] entry (powerCaps T C m) i ≐ powerPair T i m := by
  let f : PTm 2 := powerPair (fstT (var 1)) (var 0) (sndT (var 1))
  refine (sequence_decode f hi).eqTrans ?_
  ipra_congr (powerPair (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair T m, .eqRefl i, snd_pair T m] using [f,inst2,subst_powerPair]

private theorem guard (T M L m i a : PTm n) (h : Γ ⊢[PRAAx] ready T M L i)
    (ha : Γ ⊢[PRAAx] le a ((signedCap T i).pos+(signedCap T i).neg)) :
    Γ ⊢[PRAAx] covered M L i (m*(isP i*a)) := by
  unfold covered
  ipra_enter [he] with [h,ha]
  ipra_cases (isP_01 i) as [hz,hp] with [h,ha,he]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) (mul_eq_zero_of_right (mul_eq_zero_of_left hz)) he)
  have hi := prime_of_isP hp
  refine .andI (le_trans Common.one_le_two hi.andE₁) ((h.impE hi).impE (le_trans ?_ ha))
  ipra_cases (zero_or_succ a) as [hz,hs] with [he]
  · exact lt_zero_absurd _ (le_congr (.eqRefl _) (mul_eq_zero_of_right (mul_eq_zero_of_right hz)) he)
  exact Order.zero_lt_of_eq_succ hs

private theorem switch (a m i : PTm n) : Γ ⊢[PRAAx] pw i (isP i*(m*a)) ≐ pw i (m*(isP i*a)) :=
  congrAp2 powF (by ipra_ring) (.eqRefl _)

theorem bounds (T C m M L : PTm n)
    (hM : Γ ⊢[PRAAx] le one M) (h : Γ ⊢[PRAAx] support T C M L) :
    let B := powerCaps T C m
    Γ ⊢[PRAAx] close M L (numeratorProduct B C) (m*(weight T C M L).pos) (m*mass positive C T) ⋏
      close M L (denominatorProduct B C) (m*(weight T C M L).neg) (m*mass negative C T) := by
  intro B
  let f : PTm 2 := capNumerator (var 1) (var 0)
  let g : PTm 2 := capDenominator (var 1) (var 0)
  refine .andI (product f positive M L m C B T hM ?_) (product g negative M L m C B T hM ?_)
  · ipra_enter [hi]
    ipra_scope i sh Δ shifting [T,C,m,M,L]
    simp only [B,f,positive,inst2,subst_capNumerator,RationalPrimeProductHeight.subst_powerCaps,
      subst_up,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    exact .andI (((at_prime T' C' m' i hi).fstE).eqTrans (switch _ m' i))
      (guard T' M' L' m' i _ (h.allOpen.wk.impE hi) (le_add_right _ _))
  · ipra_enter [hi]
    ipra_scope i sh Δ shifting [T,C,m,M,L]
    simp only [B,g,negative,inst2,subst_capDenominator,RationalPrimeProductHeight.subst_powerCaps,
      subst_down,Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]
    have den := (congrSucc (at_prime T' C' m' i hi).sndE).eqTrans (f_pos i _).eqSymm
    exact .andI (den.eqTrans (switch _ m' i))
      (guard T' M' L' m' i _ (h.allOpen.wk.impE hi) (le_add_left _ _))

#print axioms bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalPlaceLog
