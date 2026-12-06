import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedRankBound

/-! Turn the original rank-scaled inequality into an exact one-sided
power bound, using the least dyadic rank and a cofinal scale range. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNearPowerBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open PrimeRemainderAdmissibleRanks (admissible_rank_bounds auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderHarmonicBound (remainderDen remainderNeg remainderPos)
open PrimeRemainderPairScale (pairScaleFloor pair_scale_guards)
open PrimeRemainderPairedNearBound (nearSource terminalComparisons)
open PrimeRemainderPairedRankBound (paired_rank_bound)
open PrimeRemainderPairedSourceConfiguration (Inputs originalSource)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {v : ℕ} {Δ : List (Fm PTm v)}

/-- A bound at the original rank denominator gives a power bound on
the positive excess when the rank squared covers the near cutoff. -/
theorem positive_gap_power (n m A C D K a k p t : PTm v)
    (ha : Δ ⊢[PRAAx] le one a)
    (near : Δ ⊢[PRAAx] le (pw a k) n)
    (rank : Δ ⊢[PRAAx] le n (pw m two))
    (loss : Δ ⊢[PRAAx] le K (pw a p))
    (power : Δ ⊢[PRAAx] le (two*p*t) k)
    (bound : Δ ⊢[PRAAx] le (m*A) (m*C+D*K)) :
    let E := monus A C
    Δ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro E
  have positivePart : Δ ⊢[PRAAx] le (m*E) (D*K) := by
    refine .orE (le_total A C) ?_ ?_
    · exact le_congr ((congrMul (.eqRefl m) Prf.hyp0).eqTrans (mul_zero m)).eqSymm
        (.eqRefl _) (zero_le _)
    · have split := congrMul (.eqRefl m) (eq_add_of_le (Γ := le C A :: Δ) Prf.hyp0)
      have lhs := split.eqTrans ((mul_add _ _ _).eqTrans (add_comm _ _))
      exact le_of_add_le_add_right (le_congr lhs (add_comm _ _) bound.wk)
  have square : Δ ⊢[PRAAx] le (n*pw E two) (pw D two*pw K two) :=
    le_trans (mul_le_mul_right (pw E two) rank)
      (le_congr (pw_mul_bases m E two) (pw_mul_bases D K two) (pw_le_pw two positivePart))
  have readE := (pw_mul_bases (Γ := Δ) n (pw E two) t).eqTrans (congrMul (.eqRefl _) (pw_pow E two t))
  have readD := (pw_mul_bases (Γ := Δ) (pw D two) (pw K two) t).eqTrans
    (congrMul (pw_pow D two t) (pw_pow K two t))
  have raised := le_congr readE readD (pw_le_pw t square)
  have readA : Δ ⊢[PRAAx] pw (pw a p) (two*t) ≐ pw a (two*p*t) :=
    (pw_pow a p (two*t)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))
  have paid := le_trans (le_congr (.eqRefl _) readA (pw_le_pw (two*t) loss))
    (le_trans (pw_le_pw_exp ha power) near)
  exact le_trans raised (mul_le_mul_left (pw D (two*t)) paid)

/-- The original level-logarithm and place losses, together with the
unit for the far window, are at most the 103rd power of the scale. -/
theorem polynomial_loss (a q : PTm v)
    (ha : Δ ⊢[PRAAx] le one a)
    (size : Δ ⊢[PRAAx] le (num 2816*phi q+one) a) :
    Δ ⊢[PRAAx] le (num 11*phi q*pw a (num 6)*pw (num 4*pw a (num 24)) (num 4)+one) (pw a (num 103)) := by
  let P := pw a (num 102)
  have readLog : Δ ⊢[PRAAx] pw (num 4*pw a (num 24)) (num 4) ≐ num 256*pw a (num 96) :=
    (pw_mul_bases (num 4) (pw a (num 24)) (num 4)).eqTrans
      (congrMul (pw_numeral 4 4) ((pw_pow a (num 24) (num 4)).eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))))
  have readP : Δ ⊢[PRAAx] pw a (num 6)*pw a (num 96) ≐ P :=
    (pw_add a (num 6) (num 96)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a))
  have expand : Δ ⊢[PRAAx] num 11*phi q*pw a (num 6)*pw (num 4*pw a (num 24)) (num 4)+one ≐
      num 2816*phi q*P+one :=
    (congrAdd (congrMul (.eqRefl _) readLog) (.eqRefl one)).eqTrans
      ((by ipra_ring : Δ ⊢[PRAAx] _ ≐ num 2816*phi q*(pw a (num 6)*pw a (num 96))+one).eqTrans
        (congrAdd (congrMul (.eqRefl _) readP) (.eqRefl one)))
  have sum : Δ ⊢[PRAAx] le (num 2816*phi q*P+one) ((num 2816*phi q+one)*P) :=
    le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (num 2816*phi q*P) (pw_one_le ha _))
  have readPower : Δ ⊢[PRAAx] a*P ≐ pw a (num 103) :=
    (mul_comm a P).eqTrans (pw_succ a (num 102)).eqSymm
  exact le_trans (le_congr expand.eqSymm (.eqRefl _) sum)
    (le_congr (.eqRefl _) readPower (mul_le_mul_right P size))

variable {Γ : List (Fm PTm 1)}

/-- The actual positive near remainder has decay exponent
`-1/2 + 1/(2*t)` in denominator-cleared form. The rank and auxiliary
rank are the original least-power programs at the near cutoff. -/
theorem paired_near_power_bound (s : Inputs)
    (u c n a₀ k t logB logDen dim level height vp vm gp gm eu el : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (scale : Γ ⊢[PRAAx] le
      (pairScaleFloor s.leftModulus s.rightModulus s.twist s.length s.exponent) s.geometry.scale)
    (scaleRange : Γ ⊢[PRAAx] le (pw s.geometry.scale k) n ⋏ lt n (pw s.geometry.scale (succ k)))
    (scaleLoss : Γ ⊢[PRAAx] le (num 2816*phi s.leftModulus+one) s.geometry.scale)
    (power : Γ ⊢[PRAAx] le (num 206*t) k)
    (hu : Γ ⊢[PRAAx] le one u)
    (smallScale : Γ ⊢[PRAAx] le a₀ s.geometry.scale)
    (smallPlaces : Γ ⊢[PRAAx] le c (u*pw a₀ (num 6)))
    (modulus : Γ ⊢[PRAAx] le s.leftModulus (pw s.geometry.scale (num 6)))
    (tolerance : Γ ⊢[PRAAx] le (num 13+(k+two)) s.exponent)
    (logPositive : Γ ⊢[PRAAx] le one logDen)
    (logBound : Γ ⊢[PRAAx] le logB (num 4*pw s.geometry.scale (num 24)*logDen))
    (hrv : Γ ⊢[PRAAx] le (auxiliaryRank n) dim)
    (hLevel : Γ ⊢[PRAAx] le (num 5) level)
    (terminal : Γ ⊢[PRAAx] terminalComparisons s u c n (nearRank n) logB logDen (auxiliaryRank n)
      dim level height vp vm gp gm eu el) :
    let x : PTm 1 := var 0
    let f := originalSource s s.leftModulus
    let near := nearSource s n
    let D := remainderDen near x
    let E := monus (remainderPos near x (scalarAt f.centerNeg x)) (remainderNeg near x (scalarAt f.centerPos x))
    Γ ⊢[PRAAx] le (pw n t*pw E (two*t)) (pw D (two*t)*n) := by
  intro x f near D E
  let a := s.geometry.scale
  let m := nearRank n
  let r := auxiliaryRank n
  let A := remainderPos near x (scalarAt f.centerNeg x)
  let C := remainderNeg near x (scalarAt f.centerPos x)
  let q := scalarAt near.modulus x
  let K := num 11*phi q*pw a (num 6)*pw (num 4*pw a (num 24)) (num 4)+one
  have floor := (pair_scale_guards s.leftModulus s.rightModulus s.twist s.length s.exponent a scale).andE₁
  have h4 : Γ ⊢[PRAAx] le (num 4) a := le_trans
    (le_of_eq_add (d := s.exponent+num 4) (by ipra_ring)) floor
  have ha := le_trans (Common.one_le_succ (num 3)) h4
  have hn := le_trans (pw_one_le ha k) scaleRange.andE₁
  have hm : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have hr : Γ ⊢[PRAAx] le one r := pw_one_le (Common.one_le_succ two) _
  have ranks := admissible_rank_bounds n hn
  have square : Γ ⊢[PRAAx] le n (pw m two) :=
    le_congr (.eqRefl _) (Common.pw_two m).eqSymm ranks.andE₁
  have rankCap : Γ ⊢[PRAAx] le m (pw a (k+two)) := by
    have mSquare : Γ ⊢[PRAAx] le m (m*m) :=
      le_congr (Common.mul_one_right m) (.eqRefl _) (mul_le_mul_left m hm)
    have first := le_trans mSquare ranks.andE₂.andE₁
    have second := Common.mul_le_mul h4 (le_of_lt scaleRange.andE₂)
    have read : Γ ⊢[PRAAx] a*pw a (succ k) ≐ pw a (k+two) :=
      (mul_comm a _).eqTrans ((pw_succ a (succ k)).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl a)))
    exact le_trans first (le_congr (.eqRefl _) read second)
  have qRead : q = s.leftModulus := by
    change scalarAt s.leftModulus (var 0) = s.leftModulus
    have identity : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
      funext i
      fin_cases i
      rfl
    simp only [scalarAt, identity, Syn.subst_id]
  have hLoss : Γ ⊢[PRAAx] le K (pw a (num 103)) :=
    polynomial_loss a q ha (qRead.symm ▸ scaleLoss)
  have hPower : Γ ⊢[PRAAx] le (two*num 103*t) k :=
    le_congr (by ipra_ring) (.eqRefl _) power
  have bound := paired_rank_bound s u c n m a₀ (k+two) logB logDen r dim level height vp vm gp gm eu el
    srcF srcG scale hu smallScale smallPlaces modulus rankCap tolerance logPositive logBound hr hrv hLevel terminal
  exact positive_gap_power n m A C D K a k (num 103) t ha scaleRange.andE₁ square hLoss hPower bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderNearPowerBound
