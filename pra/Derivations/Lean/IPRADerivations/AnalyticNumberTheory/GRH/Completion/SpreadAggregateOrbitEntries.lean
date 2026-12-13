import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPrefixOrbitInduced

/-! The second moment over every ordered pair of translated columns. Decoding a single flattened index recovers the two translates and the two column labels. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (scalar_congr)
open GaussianRationalMetric (qnormSq_represents)
open RationalArithmetic (represents)
open RationalFiniteSum (sum subst_sum)
open SpreadGramEntries (Coordinates)
open SpreadGramCovariance (normBody data)
open SpreadTranslatedTable (correlation subst_correlation panel panel_at gram_at index numerator_at)
open SpreadTranslatedMoment (payload subst_payload fourth)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def summand (T : PTm 3) (G L d y t : PTm n) :=
  let r := quo t (G*d)
  let c := rem t (G*d)
  correlation T L d (quo r d) (rem r d) (quo c d) (rem c d) y

def body (T : PTm 3) : PTm 2 :=
  let u := var 1
  summand T (fstT u) (fstT (sndT u)) (fstT (sndT (sndT u))) (sndT (sndT (sndT u))) (var 0)

def total (T : PTm 3) (G L d y : PTm n) := sum (body T) ((G*d)*(G*d)) (payload G L d y)

ipra_subst summand
ipra_subst total

theorem read (T : PTm 3) (G L d y t : PTm n) :
    Γ ⊢[PRAAx] inst2 (body T) t (payload G L d y) ≐ summand T G L d y t := by
  ipra_eval [body,payload,subst_summand]

theorem entry (X : Coordinates) (T : PTm 3) (G L d x y R t : PTm n)
    (hR : Γ ⊢[PRAAx] le one R)
    (p : Γ ⊢[PRAAx] panel X T G L d x y R)
    (hG : Γ ⊢[PRAAx] le one G) (hD : Γ ⊢[PRAAx] le one d)
    (ht : Γ ⊢[PRAAx] lt t ((G*d)*(G*d))) :
    Γ ⊢[PRAAx] represents (inst2 (body T) t (payload G L d y))
      (ZT.ofNat (inst2 (normBody X) t (data G d L x))) (fourth R) := by
  have hN := Common.pos_of_one_le (Common.one_le_mul _ _ hG hD)
  have nd := Common.pos_of_one_le hD
  have cut := div_mod_at (x := t) hN
  have row := div_mod_at (x := quo t (G*d)) nd
  have col := div_mod_at (x := rem t (G*d)) nd
  have hr := Division.quo_lt_of_lt_mul hN ht
  have hg := Division.quo_lt_of_lt_mul nd (lt_congr (.eqRefl _) (mul_comm _ _) hr)
  have hh := Division.quo_lt_of_lt_mul nd (lt_congr (.eqRefl _) (mul_comm _ _) cut.andE₂)
  have pos := cut.andE₁.eqTrans (congrAdd
    ((mul_comm _ _).eqTrans (congrMul (row.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))) (.eqRefl _)))
    (col.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))))
  have e := gram_at X _ _ L G d _ _ x R _ _
    (panel_at _ _ _ _ _ _ _ _ _ p hg) (panel_at _ _ _ _ _ _ _ _ _ p hh)
    hR row.andE₂ col.andE₂ hh
  have num := (congrInst2 (normBody X) pos (.eqRefl (data G d L x))).eqTrans (numerator_at _ _ _)
  refine scalar_congr (read T G L d y t).eqSymm ?_ (.eqRefl _)
    (qnormSq_represents _ _ _ (Common.one_le_mul _ _ hR hR) e)
  exact ZT.derive (by rw [ZT.toZ_ofNat,ZT.toZ_ofNat,natEq num,index])

#print axioms read
#print axioms entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadAggregateOrbit
