import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLevelUpper

/-! The class counts, restriction and exceptional-prime loss fit
within half of the original archimedean cubic-logarithm error. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchBranchReserve

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open BehrendOriginalPlaces (coefficient l0)
open CenteredGeometricPrimeModelGuard (totient_positive)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds auxiliaryRank)
open PrimeRemainderAdmissibleSeparation (selected_scale_separation)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (atNear cutoffFloor cofinal_guards nearExponent)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_place_ratio radix_room totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderHarmonicBound (logNum)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchLevelReadback (log_mono)
open TerminalGainCofinalSource (data)
open private log_lower from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchLoss

variable {n : ℕ} {Γ : List (Fm PTm n)}

def overhead (x m : PTm n) :=
  pw x (num 70)+two*(m*pw x (num 30)+pw x (num 60)+m*pw x (num 50))

private theorem overhead_le (x m : PTm n) (hx : Γ ⊢[PRAAx] le two x)
    (rank : Γ ⊢[PRAAx] le (m*m) (num 4*x)) :
    Γ ⊢[PRAAx] le (overhead x m) (pw x (num 99)) := by
  have h₁ := le_trans Common.one_le_two hx
  have four := le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two hx)
  have m3 : Γ ⊢[PRAAx] le m (pw x (num 3)) := by
    have mm : Γ ⊢[PRAAx] le m (m*m) := le_congr (.eqRefl m) (Common.pw_two m) (le_base_pw Common.one_le_two)
    exact le_trans (le_trans mm rank)
      (le_congr (.eqRefl _) (pw_succ x two).eqSymm (mul_le_mul_right x four))
  have product (e : ℕ) (paid : Γ ⊢[PRAAx] le (num 3+num e) (num 70)) :
      Γ ⊢[PRAAx] le (m*pw x (num e)) (pw x (num 70)) :=
    le_trans (le_congr (.eqRefl _) (pw_add x (num 3) (num e)).eqSymm
        (mul_le_mul_right (pw x (num e)) m3)) (pw_le_pw_exp h₁ paid)
  have low30 := product 30 (by ipra_le!)
  have low50 := product 50 (by ipra_le!)
  have low60 := pw_le_pw_exp h₁ (show Γ ⊢[PRAAx] le (num 60) (num 70) by ipra_le!)
  have sum : Γ ⊢[PRAAx] le (overhead x m) (num 7*pw x (num 70)) := by
    ipra_le! with [low30,low50,low60] using [overhead]
  have seven : Γ ⊢[PRAAx] le (num 7) (pw x (num 3)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 7) (num 8) by ipra_le!)
      (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw (num 3) hx))
  have pay : Γ ⊢[PRAAx] le (num 7*pw x (num 70)) (pw x (num 73)) :=
    le_congr (.eqRefl _) ((pw_add x (num 3) (num 70)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl x))) (mul_le_mul_right (pw x (num 70)) seven)
  exact le_trans sum (le_trans pay (pw_le_pw_exp h₁ (by ipra_le!)))

private theorem half_gap_le (x m r : PTm n) (hx : Γ ⊢[PRAAx] le two x)
    (rank : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (aux : Γ ⊢[PRAAx] le r (num 3*pw x (num 5))) :
    Γ ⊢[PRAAx] le (num 50*(m*m)*pw r (num 8)) (pw x (num 65)) := by
  have three : Γ ⊢[PRAAx] le (num 3) (pw x two) :=
    le_trans (show Γ ⊢[PRAAx] le (num 3) (num 4) by ipra_le!)
      (le_congr (pw_numeral 2 2) (.eqRefl _) (pw_le_pw two hx))
  have around : Γ ⊢[PRAAx] le r (pw x (num 7)) :=
    le_trans aux (le_congr (.eqRefl _) ((pw_add x two (num 5)).eqSymm.eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl x))) (mul_le_mul_right (pw x (num 5)) three))
  have gap : Γ ⊢[PRAAx] le (pw r (num 8)) (pw x (num 56)) :=
    le_congr (.eqRefl _) ((pw_pow x (num 7) (num 8)).eqTrans
      (congrAp2 powF (by ipra_ring) (.eqRefl x))) (pw_le_pw (num 8) around)
  have margin : Γ ⊢[PRAAx] le (num 200) (pw x (num 8)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 200) (num 256) by ipra_le!)
      (le_congr (pw_numeral 2 8) (.eqRefl _) (pw_le_pw (num 8) hx))
  have first : Γ ⊢[PRAAx] le (num 50*(m*m)*pw r (num 8)) (num 200*x*pw x (num 56)) :=
    le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul (mul_le_mul_left (num 50) rank) gap)
  have grow : Γ ⊢[PRAAx] pw x (num 8)*x*pw x (num 56) ≐ pw x (num 65) := by
    refine (show Γ ⊢[PRAAx] pw x (num 8)*x*pw x (num 56) ≐ pw x (num 8)*(pw x (num 56)*x) by ipra_ring).eqTrans ?_
    exact (congrMul (.eqRefl _) (pw_succ x (num 56)).eqSymm).eqTrans
      (((pw_add x (num 8) (num 57)).eqSymm).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl x)))
  exact le_trans first (le_congr (by ipra_ring) ((by ipra_ring :
    Γ ⊢[PRAAx] pw x (num 8)*(x*pw x (num 56)) ≐ pw x (num 8)*x*pw x (num 56)).eqTrans grow)
    (mul_le_mul_right (x*pw x (num 56)) margin))

/-- The original restriction inequality uses one half of the
cubic-logarithm error for its three finite expenses. -/
theorem paid (x b m r f p M L : PTm n)
    (hx : Γ ⊢[PRAAx] le two x) (hf : Γ ⊢[PRAAx] le one f)
    (hM : Γ ⊢[PRAAx] le one M)
    (scale : Γ ⊢[PRAAx] le (pw x (num 99)) b)
    (rank : Γ ⊢[PRAAx] le (m*m) (num 4*x))
    (aux : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (cap : Γ ⊢[PRAAx] le p (pw b (num 25*m)))
    (fit : Γ ⊢[PRAAx] le (M*pw b (num 25*m)) L)
    (logs : Γ ⊢[PRAAx] le (num 16*fact L) (logNum M (fact L) b)) :
    let a := x*b
    let F := fact L
    let A := logNum M F b
    Γ ⊢[PRAAx] le (two*(F*F)*(F*overhead x m+f*m*pw r (num 8)*logNum M F p+num 32*f*a*A))
      (f*a*pw A (num 3)) := by
  intro a F A
  have h₁ := le_trans Common.one_le_two hx
  have b₁ := le_trans (pw_one_le h₁ _) scale
  have step : Γ ⊢[PRAAx] le (quo F M) F :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (quo F M) hM))
      (Division.mul_quo_le (Common.pos_of_one_le hM))
  have fLog : Γ ⊢[PRAAx] le F A := le_trans (by ipra_le!) logs
  have pLog := le_trans (log_mono M F p _ (pw_one_le b₁ _) cap)
    (harmonic_log_numerator_pow_bounds hM b₁ fit).andE₂
  have pTop : Γ ⊢[PRAAx] le (logNum M F p) (num 50*m*A) := by
    have sum := add_le_add_left A (le_trans step fLog)
    change Γ ⊢[PRAAx] le (logNum M F p) (num 25*m*(A+quo F M)) at pLog
    exact le_trans pLog (le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left (num 25*m) sum))
  have aB : Γ ⊢[PRAAx] le b a := le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b h₁)
  have pre := le_trans (overhead_le x m hx rank) (le_trans scale aB)
  have fBound : Γ ⊢[PRAAx] le (F*overhead x m) (f*a*A) :=
    le_congr (mul_comm _ _) (.eqRefl _)
      (Common.mul_le_mul (le_trans pre (le_congr (one_mul a) (.eqRefl _) (mul_le_mul_right a hf))) fLog)
  have gap := le_trans (half_gap_le x m r hx rank aux)
    (le_trans (pw_le_pw_exp h₁ (by ipra_le!)) (le_trans scale aB))
  have loss : Γ ⊢[PRAAx] le (f*m*pw r (num 8)*logNum M F p) (f*a*A) := by
    have read : Γ ⊢[PRAAx] (f*m*pw r (num 8))*(num 50*m*A) ≐ (f*(num 50*(m*m)*pw r (num 8)))*A := by
      ipra_ring
    exact le_trans (le_congr (.eqRefl _) read (mul_le_mul_left (f*m*pw r (num 8)) pTop))
      (mul_le_mul_right A (mul_le_mul_left f gap))
  have charge : Γ ⊢[PRAAx] le (F*overhead x m+f*m*pw r (num 8)*logNum M F p+num 32*f*a*A)
      (num 34*f*a*A) := by ipra_le! with [fBound,loss]
  have square : Γ ⊢[PRAAx] le (num 256*(F*F)) (A*A) :=
    le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul logs logs)
  have small : Γ ⊢[PRAAx] le (num 68*(F*F)) (A*A) :=
    le_trans (mul_le_mul_right (F*F) (show Γ ⊢[PRAAx] le (num 68) (num 256) by ipra_le!)) square
  have cube : Γ ⊢[PRAAx] (A*A)*A ≐ pw A (num 3) := (congrMul (Common.pw_two A) (.eqRefl A)).eqSymm.eqTrans (pw_succ A two).eqSymm
  exact le_trans (mul_le_mul_left (two*(F*F)) charge)
    (le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (f*a*A)*(A*A) ≐ (f*a)*((A*A)*A)).eqTrans
      (congrMul (.eqRefl _) cube)) (mul_le_mul_left (f*a*A) small))

variable {Δ : List (Fm PTm 1)}

/-- The cofinal proof uses the original half-gap, the actual
exceptional prime bound, and the actual conductor place count. -/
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
    let A := logNum M (fact L) z.base
    let a := x*z.base
    let F := fact L
    let m := z.lifts
    let f := z.placeCount
    Δ ⊢[PRAAx] le (two*(F*F)*(F*overhead x m+
      f*m*pw (auxiliaryRank x) (num 8)*logNum M F P+num 32*f*a*A))
      (f*a*pw A (num 3)) := by
  intro z A a F m f
  let u := length z.places
  let c := totalPlaceCount x
  let W := (atNear s x t).geometry.scale
  let N := z.far
  let b := z.base
  have baseLarge : Δ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  have ratio := fixed_place_ratio s x t baseLarge (radix_room s x t large)
  have scales := selected_scale_separation s x t u c W B srcF srcG baseLarge ratio.andE₁ (le_refl W) ratio.andE₂ hB
  have hx := scales.andE₁
  have rank := admissible_rank_bounds x hx
  have hm : Δ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have near := scales.andE₂.andE₁
  have far := scales.andE₂.andE₂.andE₁
  have Nb : Δ ⊢[PRAAx] le N b := le_trans (le_base_pw (Common.one_le_succ (num 999999))) far
  have x99 : Δ ⊢[PRAAx] le (pw x (num 99)) b :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) (le_trans near Nb)
  have guards := cofinal_guards s x t baseLarge
  have w₂ : Δ ⊢[PRAAx] le two W := le_trans (by ipra_le!) guards.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
  have x₂ : Δ ⊢[PRAAx] le two x :=
    le_trans w₂ (le_trans (le_base_pw (show Δ ⊢[PRAAx] le one (nearExponent t) by ipra_pos using [nearExponent]))
      guards.andE₁.andE₁)
  have cfd := cofinal_cutoff_bounds s x t srcF srcG large
  have wide : Δ ⊢[PRAAx] le (pw two (num 34)) b :=
    le_trans (pw_le_pw_exp Common.one_le_two
      (le_trans (show Δ ⊢[PRAAx] le (num 34) (num 62501) by ipra_le!)
        (le_trans cfd.andE₁ (le_base_pw Common.one_le_two))))
      (le_trans cfd.andE₂.andE₂.andE₂.andE₁ Nb)
  have hLen : Δ ⊢[PRAAx] le (M*b) F :=
    le_trans (mul_le_mul_left M (le_base_pw (show Δ ⊢[PRAAx] le one (num 25*m) by ipra_pos [hm])))
      (le_trans fit (LeanProofs.IPRA.AnalyticNumberTheory.PsiModulus.le_fact L))
  have logs := log_lower M F b hM wide hLen
  have hφ := totient_positive s.leftModulus srcF.andE₁
  have hf : Δ ⊢[PRAAx] le one f := by
    change Δ ⊢[PRAAx] le one (c*phi s.leftModulus)
    ipra_pos [hφ] using [c,totalPlaceCount,coefficient,l0]
  exact paid x b m (auxiliaryRank x) f P M L x₂ hf hM x99 rank.andE₂.andE₁
    rank.andE₂.andE₂.andE₂.andE₁ cap fit logs

#print axioms paid
#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchBranchReserve
