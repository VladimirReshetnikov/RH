import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelUpper

/-! The ordinary prefix and exceptional prime together cost at
most one weight base in the original flooring charge. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchRounding

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open PrimeRemainderAdmissibleMultiple (baseExponent cutoffExponent weight_base_window)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds)
open PrimeRemainderAdmissibleScale (cutoff_log_dyadic_bounds)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchLevelReadback (log_mono)
open TerminalGainCofinalSource (data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem exponent_bound (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] le (succ (baseExponent N)+one) (pw N (num 15)) := by
  have ones := LeanProofs.IPRA.Analysis.RationalClosure.succ_le_two_pow (Γ := Γ) N
  have bits := Common.succ_le_succ (blog_le_of_le_pw (le_trans (le_succ_self N) ones))
  have sq : Γ ⊢[PRAAx] le (succ N) (pw N two) := by
    have double := mul_le_mul_right N hN
    have twice : Γ ⊢[PRAAx] le (succ N) (two*N) := by ipra_le! with [hN]
    exact le_trans twice (le_congr (.eqRefl _) (Common.pw_two N).eqSymm double)
  have power := le_congr (.eqRefl _) (pw_pow N two (num 6))
    (pw_le_pw (num 6) (le_trans bits sq))
  have four := le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two hN)
  have twelve : Γ ⊢[PRAAx] le (baseExponent N) (pw N (num 14)) := by
    refine le_congr (.eqRefl _) ?_ (Common.mul_le_mul four power)
    exact ((pw_add N two (two*num 6)).eqSymm).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))
  have tall : Γ ⊢[PRAAx] le two (pw N (num 14)) :=
    le_trans hN (le_base_pw (Common.one_le_succ (num 13)))
  have step : Γ ⊢[PRAAx] le (succ (baseExponent N)+one) (pw N (num 14)*two) := by
    ipra_le! with [twelve,tall]
  exact le_trans step (le_congr (.eqRefl _) (pw_succ N (num 14)).eqSymm (mul_le_mul_left _ hN))

private theorem paid (N b p m M L : PTm n)
    (hN : Γ ⊢[PRAAx] le two N) (hb : Γ ⊢[PRAAx] le one b)
    (hM : Γ ⊢[PRAAx] le one M) (mCap : Γ ⊢[PRAAx] le m (num 4*N))
    (bUpper : Γ ⊢[PRAAx] le b (pw two (succ (baseExponent N))))
    (bLower : Γ ⊢[PRAAx] le (pw N (num 24)) b)
    (cap : Γ ⊢[PRAAx] le p (pw b (num 25*m)))
    (paid : Γ ⊢[PRAAx] le (M*pw b (num 25*m)) L) :
    let F := fact L
    Γ ⊢[PRAAx] le (N*(N*F)+logNum M F p) (b*F) := by
  intro F
  let J := num 25*m
  let B := pw b J
  have pLog := le_trans (log_mono M F p B (pw_one_le hb _) cap)
    (harmonic_log_numerator_pow_bounds hM hb paid).andE₂
  have bound := (cutoff_log_dyadic_bounds M F b zero (succ (baseExponent N)) hM
    (le_congr (pw_zero two).eqSymm (.eqRefl _) hb) bUpper).andE₂
  have oneUnit : Γ ⊢[PRAAx] le (quo F M) F :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo F M) hM))
      (Division.mul_quo_le (Common.pos_of_one_le hM))
  have exponent : Γ ⊢[PRAAx] le (logNum M F b+quo F M) (pw N (num 15)*F) := by
    ipra_le! with [bound,oneUnit,mul_le_mul_right F (exponent_bound N hN)] using [F]
  have hundred : Γ ⊢[PRAAx] le (num 100) (pw N (num 7)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 100) (num 128) by ipra_le!)
      (le_congr (pw_numeral 2 7) (.eqRefl _) (pw_le_pw (num 7) hN))
  have height : Γ ⊢[PRAAx] le J (pw N (num 8)) :=
    le_trans (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 25) mCap))
      (le_congr (.eqRefl _) (pw_succ N (num 7)).eqSymm (mul_le_mul_right N hundred))
  have boundP : Γ ⊢[PRAAx] le (logNum M F p) (pw N (num 23)*F) := by
    change Γ ⊢[PRAAx] le (logNum M F p) (J*(logNum M F b+quo F M)) at pLog
    refine le_trans pLog (le_congr (.eqRefl _) ?_ (Common.mul_le_mul height exponent))
    exact (mul_assoc _ _ _).eqSymm.eqTrans (congrMul
      ((pw_add N (num 8) (num 15)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl _))) (.eqRefl F))
  have square : Γ ⊢[PRAAx] le (N*(N*F)) (pw N (num 23)*F) :=
    le_congr ((congrMul (Common.pw_two N) (.eqRefl F)).eqTrans (mul_assoc _ _ _)) (.eqRefl _)
      (mul_le_mul_right F (pw_le_pw_exp (le_trans Common.one_le_two hN) (by ipra_le!)))
  have ceiling : Γ ⊢[PRAAx] le (two*(pw N (num 23)*F)) (pw N (num 24)*F) := by
    have value : Γ ⊢[PRAAx] N*(pw N (num 23)*F) ≐ (pw N (num 23)*N)*F := by ipra_ring
    exact le_congr (.eqRefl _) (value.eqTrans (congrMul (pw_succ N (num 23)).eqSymm (.eqRefl F)))
      (mul_le_mul_right (pw N (num 23)*F) hN)
  exact le_trans (le_congr (.eqRefl _) (by ipra_ring) (add_le_add₂ square boundP))
    (le_trans ceiling (mul_le_mul_right F bLower))

variable {Δ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t B P M L : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B)
    (hM : Δ ⊢[PRAAx] le one M)
    (cap : let z := data s x t B P
      Δ ⊢[PRAAx] le P (pw z.base (num 25*z.lifts)))
    (fit : let z := data s x t B P
      Δ ⊢[PRAAx] le (M*pw z.base (num 25*z.lifts)) L) :
    let z := data s x t B P
    let F := fact L
    Δ ⊢[PRAAx] le (z.far*(z.far*F)+logNum M F z.exceptionPrime) (z.base*F) := by
  intro z F
  let a := (atNear s x t).geometry.scale
  let u := length z.places
  let c := totalPlaceCount x
  let N := z.far
  let q := z.conductor
  let b := z.base
  let m := z.lifts
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have scales := selected_scale_separation s x t u c a B srcF srcG baseLarge ratio.andE₁ (le_refl a) ratio.andE₂ hB
  have near := le_trans (le_base_pw (Common.one_le_succ (num 999999))) scales.andE₂.andE₁
  have far := scales.andE₂.andE₂.andE₁
  have cfd := cofinal_cutoff_bounds s x t srcF srcG large
  have hN : Δ ⊢[PRAAx] le two N := by
    have exp : Δ ⊢[PRAAx] le one (pw a two) := pw_one_le (le_trans (by ipra_le!) cfd.andE₁) _
    exact le_trans (le_congr (pw_one two) (.eqRefl _) (pw_le_pw_exp Common.one_le_two exp)) cfd.andE₂.andE₂.andE₂.andE₁
  have mCap : Δ ⊢[PRAAx] le m (num 4*N) :=
    le_trans (le_congr (.eqRefl m) (Common.pw_two m) (le_base_pw Common.one_le_two))
      (le_trans (admissible_rank_bounds x scales.andE₁).andE₂.andE₁ (mul_le_mul_left (num 4) near))
  have upper := (weight_base_window q N cfd.andE₂.andE₁ (le_trans Common.one_le_two hN) cfd.andE₂.andE₂.andE₁).andE₂
  have lowerB : Δ ⊢[PRAAx] le (pw N (num 24)) b :=
    le_trans (pw_le_pw_exp (le_trans Common.one_le_two hN) (by ipra_le!)) far
  exact paid N b P m M L hN (le_trans (Common.one_le_succ (num 4)) scales.andE₂.andE₂.andE₂.andE₁)
    hM mCap (le_of_lt upper.andE₂) lowerB cap fit

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchRounding
