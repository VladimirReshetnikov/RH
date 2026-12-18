import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRounding
import IPRADerivations.Combinatorics.WeightedTests.MatrixTupleGridBound

/-! # The order of the simultaneous group times the grid denominator

A tuple and its grid denominator together take at most 88 times the
seventeenth power of the far cutoff in binary digits per place. The
weight base exceeds the twenty-fourth power of that cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryQueryGridSize

open_ipra
open LeanProofs.IPRA.Analysis.GaussianGeometricProduct (predecessor_le)
open LeanProofs.IPRA.Analysis.RationalCenteredFrame (gridDenominator)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total grid_scale_dyadic)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleMultiple (baseExponent weight_base_window)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixedPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinalBase farCutoff cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (sourceRank)
open SpreadDualVolume (dimension upper)
open SpreadLinkChosenPrime (rank)
open private exponent_bound from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRounding

theorem scale {n : ℕ} {Γ : List (Fm PTm n)} {q p b N d f g k : PTm n}
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (bq : Γ ⊢[PRAAx] le q (pw b (num 11))) (bp : Γ ⊢[PRAAx] le p (pw b (num 11)))
    (hN : Γ ⊢[PRAAx] le two N) (width : Γ ⊢[PRAAx] le (pw N (num 24)) b)
    (height : Γ ⊢[PRAAx] le b (pw two (pw N (num 15))))
    (shape : Γ ⊢[PRAAx] d ≐ dimension g k)
    (hd : Γ ⊢[PRAAx] le one d) (hdf : Γ ⊢[PRAAx] le d f) (hf : Γ ⊢[PRAAx] le f N) :
    let e := pred (upper g k*f)
    Γ ⊢[PRAAx] le (total q p d f * gridDenominator q p (pw q e * pw p e)) (pw two (b*f)) := by
  intro e
  let B := pw N (num 15)*num 11
  have upperBound : Γ ⊢[PRAAx] le (upper g k) (d*d) := by
    ipra_rw [shape]
    ipra_le! using [upper,dimension]
  have he : Γ ⊢[PRAAx] le e (d*d*f) :=
    le_trans (predecessor_le _) (mul_le_mul_right f upperBound)
  have alphabet : Γ ⊢[PRAAx] le (pw b (num 11)) (pw two B) :=
    le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw (num 11) height)
  have bits := grid_scale_dyadic hq hp hd (le_trans hd hdf) he (le_trans bq alphabet)
    (le_trans bp alphabet)
  have h := le_trans hdf hf
  have num88 : Γ ⊢[PRAAx] le (num 88) (pw N (num 7)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 88) (num 128) by ipra_le!)
      (le_congr (pw_numeral 2 7) (.eqRefl _) (pw_le_pw (num 7) hN))
  have fit : Γ ⊢[PRAAx] le (num 8*B*(d*d*f)) (pw N (num 24)*f) := by
    have paid := mul_le_mul_right f (mul_le_mul_left (pw N (num 15))
      (Common.mul_le_mul num88 (Common.mul_le_mul h h)))
    exact le_congr (by unfold B; ipra_ring) (by ipra_pow_eq) paid
  exact le_trans bits (pw_le_pw_exp Common.one_le_two (le_trans fit (mul_le_mul_right f width)))

theorem cofinal {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus) :
    let b := cofinalBase s x t
    let N := farCutoff s x t
    let d := dimension (rank (nearRank x)) (sourceRank x)
    let f := fullCount s.leftModulus x
    Γ ⊢[PRAAx] le one x ⋏ le two N ⋏ le (pw N (num 24)) b ⋏ le b (pw two (pw N (num 15))) ⋏
      le one d ⋏ le d f ⋏ le f N := by
  intro b N d f
  let u := length (fixedPlaces s x t)
  let c := totalPlaceCount x
  let a := (atNear s x t).geometry.scale
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t floor (radix_room s x t large)
  have sep := selected_scale_separation s x t u c a one srcF srcG floor ratio.andE₁ (le_refl a)
    ratio.andE₂ (le_refl one)
  have hx := sep.andE₁
  have count := SpreadMassCofinal.cutoff_bounds s x t srcF.andE₁ floor
  have hN : Γ ⊢[PRAAx] le two N := le_trans (le_trans (by ipra_le!) count.andE₁)
    (le_trans (le_base_pw (Common.one_le_succ (num 999999))) sep.andE₂.andE₁)
  have width : Γ ⊢[PRAAx] le (pw N (num 24)) b :=
    le_trans (pw_le_pw_exp (le_trans Common.one_le_two hN) (by ipra_le!)) sep.andE₂.andE₂.andE₁
  have cfd := (cofinal_cutoff_bounds s x t srcF srcG large).andE₂
  have win := weight_base_window _ N cfd.andE₁ (le_trans Common.one_le_two hN) cfd.andE₂.andE₁
  have hi : Γ ⊢[PRAAx] le (succ (baseExponent N)) (pw N (num 15)) :=
    le_trans (le_add_right _ _) (exponent_bound N hN)
  have cap := le_trans (le_of_lt win.andE₂.andE₂) (pw_le_pw_exp Common.one_le_two hi)
  have size := SpreadSplit.Bessel.cofinal_level_sizes s x t srcF srcG large six
  have hf : Γ ⊢[PRAAx] le f N := le_trans count.andE₂
    (le_trans (pw_le_pw_exp hx (by ipra_le!)) sep.andE₂.andE₁)
  exact .andI hx (.andI hN (.andI width (.andI cap (.andI (le_trans Common.one_le_two size.andE₂.andE₁)
    (.andI size.andE₂.andE₂.andE₂ hf)))))

#print axioms scale
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryQueryGridSize
