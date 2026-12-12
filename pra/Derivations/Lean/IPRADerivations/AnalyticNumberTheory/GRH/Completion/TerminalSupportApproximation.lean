import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSupportBudget

/-! A coefficient observation can be compared with a different
finite table. The comparison error and dyadic rounding each take
at most half a unit in the total Euclidean sum. -/

set_option autoImplicit false
set_option maxHeartbeats 760000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportApproximation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalDistanceOrder (norm_from_distance_same)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalArgmin (rationalLE)
open TerminalGeneratorProjection (target)
open TerminalRateCeiling (under)
open TerminalRateMargin (cap)
open TerminalRestrictedMass (size)
open TerminalSupportBudget (cover_of_count)
open TerminalSupportEnvelope (heights envelope aggregate)
open TerminalSupportMass (count)
open TerminalThetaPolynomial (support)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def padded (a : PTm 2) : PTm 2 :=
  fstT (var 1)+inst2 a (var 0) (sndT (var 1))

def close (v a : PTm 2) (U m i X y B d : PTm n) := Fm.all (lt (var 0) (Syn.shift X) ⟶
  distanceBounded (target (cell (support (Syn.shift U)) (var 0) zero) (Syn.shift m) (Syn.shift i))
    (inst2 v (var 0) (Syn.shift y)) (Syn.shift d) (Syn.shift B) ⋏
  bounded (inst2 v (var 0) (Syn.shift y)) (inst2 a (var 0) (Syn.shift y)) (Syn.shift B))

ipra_subst close [Syn.subst_shift,Syn.shift_subst]

theorem padded_at (a : PTm 2) (j d y : PTm n) :
    Γ ⊢[PRAAx] inst2 (padded a) j (pairT d y) ≐ d+inst2 a j y := by
  ipra_eval [padded]
  exact congrAdd (.eqRefl d) (congrInst2 a (.eqRefl j) (snd_pair d y))

theorem padded_total (a : PTm 2) (X d y : PTm n) :
    Γ ⊢[PRAAx] heights (padded a) X (pairT d y) ≐ X*d+heights a X y := by
  unfold heights
  ipra_induct_upto X
  · exact (sum_zero _ _).eqTrans ((congrAdd (zero_mul d) (sum_zero a y)).eqTrans (zero_add zero)).eqSymm
  · ipra_step [ih,_hj]
    ipra_scope j sh Δ shifting [d,y]
    change Δ ⊢[PRAAx] ap2 (sumF (padded a)) j (pairT d' y') ≐
      j*d'+ap2 (sumF a) j y' at ih
    have left := (sum_succ' (Γ := Δ) (padded a) j (pairT d' y')).eqTrans
      (congrAdd ih (padded_at a j d' y'))
    have right := congrAdd (.eqRefl (succ j*d')) (sum_succ' (Γ := Δ) a j y')
    exact left.eqTrans (Prf.eqTrans (by ipra_ring) right.eqSymm)

theorem rows (v a : PTm 2) (U m i X y B d : PTm n)
    (hb : Γ ⊢[PRAAx] le one B) (h : Γ ⊢[PRAAx] close v a U m i X y B d) :
    Γ ⊢[PRAAx] envelope (padded a) U m i X (pairT d y) B := by
  unfold envelope
  ipra_enter [hj] with [hb,h]
  ipra_scope j sh Δ shifting [d,y]
  ipra_specialize h at j as p with [hj] using [close]
  exact GaussianRationalReciprocal.bound_congr (.eqRefl _) (padded_at a j d' y').eqSymm (.eqRefl _)
    (norm_from_distance_same hb p.andE₁ p.andE₂)

theorem rounded (v a : PTm 2) (U m i X y B d k A E : PTm n)
    (hb : Γ ⊢[PRAAx] le one B)
    (room : Γ ⊢[PRAAx] le (two*X) (unit k))
    (prec : Γ ⊢[PRAAx] le (two*X*d) B)
    (h : Γ ⊢[PRAAx] close v a U m i X y B d)
    (hA : Γ ⊢[PRAAx] le E A)
    (total : Γ ⊢[PRAAx] le (heights a X y*E) (A*B)) :
    Γ ⊢[PRAAx] le (two*count U m i X k*(one*one*E)) (two*two*A*unit k) := by
  have err := aggregate _ _ _ _ _ _ _ k hb (rows v a U m i X y B d hb h)
  have exactSum := natEq (padded_total (Γ := Γ) a X d y)
  apply RationalValueBounds.positive_cancel hb
  ipra_le (2*𝔞 E*sl err + 2*𝔞 (unit k)*sl total + 𝔞 B*𝔞 E*sl room +
    𝔞 E*𝔞 (unit k)*sl prec + 2*𝔞 B*𝔞 (unit k)*sl hA)
    with (-2*𝔞 E*𝔞 (unit k)*exactSum)

theorem cover (v a : PTm 2) (U m i X y B d A E J Y : PTm n)
    (hJ : Γ ⊢[PRAAx] le one J)
    (hb : Γ ⊢[PRAAx] le one B)
    (prec : Γ ⊢[PRAAx] le (two*X*d) B)
    (h : Γ ⊢[PRAAx] close v a U m i X y B d)
    (hA : Γ ⊢[PRAAx] le E A)
    (total : Γ ⊢[PRAAx] le (heights a X y*E) (A*B))
    (src : Γ ⊢[PRAAx] under A E J (ZT.ofNat (J*Y))) :
    Γ ⊢[PRAAx] rationalLE (size U m i X) (cap J (ZT.ofNat (J*succ (succ Y)))) :=
  cover_of_count _ _ _ _ (binaryLength (two*X)) _ _ _ _ hJ
    (rounded v a _ _ _ _ _ _ _ _ _ _ hb (binary_length_correct _).andE₁ prec h hA total) src

#print axioms rounded
#print axioms cover

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSupportApproximation
