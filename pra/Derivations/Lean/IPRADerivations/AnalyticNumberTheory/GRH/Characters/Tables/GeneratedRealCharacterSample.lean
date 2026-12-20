import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Tables.GeneratedRealCharacterTable
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.HalfTurnReadback
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Characters.ChangedLevelCharacterSamples
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.BinderTactics

/-! The signed coefficients of the generated real packet approximate its
own original Machin character samples. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.AnalyticNumberTheory.Multiplicative (rem_lt')
open GeneratedExponentTables (block count block_entry)
open RawExponentTableProgram (totientT)
open RawCharacterVerifier (nonzeroT)
open ChangedLevelExponentPacketValidity (sourceDigit_read)
open ChangedLevelCharacterSamples (sample)
open GeneratedRealCharacterDigits (squarePrincipal)
open GeneratedRealCharacterTable (digit digit_exponent exponent_bound)
open GeneratedRealSignBits (positive negative signs_zero signs_one signs_negative)
open CharacterRootObservation (rootSample rootSample_canonical subst_rootSample)
open CharacterHalfTurnReadback (halfTurnClock half_turn_near_negative_one)
open CharacterCyclicRootMultiplication (root_at_zero)
open StandardGaussianFiniteFolds (naturalPoint)
open NonprincipalExponentCoefficient (subst_naturalPoint)
open GaussianRationalHorner (qmul qzero canonical_unique ofGaussian_canonical ofGaussian_represents zero_represents)
open GaussianRationalSyntheticDivision (qone qone_canonical qzero_canonical qmul_congr qmul_zero_left qzero_add)
open GaussianRationalMetric (distanceBounded qsub qnegative qnegative_canonical)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianCoefficientNormOrder (qsub_self)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The rational real number represented by the two compiled sign bits. -/
def signedPoint (q o r : PTm n) : PTm n :=
  qsub (naturalPoint (positive (digit q o r))) (naturalPoint (negative (digit q o r)))

ipra_subst signedPoint [GeneratedRealCharacterTable.subst_digit,GeneratedRealSignBits.subst_positive,
  GeneratedRealSignBits.subst_negative,subst_naturalPoint,GaussianRationalMetric.subst_qsub]

private theorem nat_congr {x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] naturalPoint x ≐ naturalPoint y := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [h] using [subst_naturalPoint]

private theorem nat_zero : Γ ⊢[PRAAx] naturalPoint (zero : PTm n) ≐ qzero :=
  canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl one)) qzero_canonical
    (le_refl one) (ofGaussian_represents _ _ (le_refl one)) (zero_represents one)

private theorem raw_sample (q o c N : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    let r := rem N q
    let d := digit q o r
    Γ ⊢[PRAAx] sample q o c N ≐ qmul (naturalPoint (nonzeroT d))
      (rootSample c (totientT q) (monus d one)) := by
  intro r d
  have de := sourceDigit_read q o r ho (rem_lt' hq N)
  have ord : Γ ⊢[PRAAx] fstT (entry (block q) o) ≐ totientT q := by
    ipra_rw [block_entry q o ho, fst_pair]
  unfold sample NonprincipalExponentCoefficient.valueRow
  dsimp only []
  ipra_rw [de, ord]

private theorem visible_root (q o c N : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hd : Γ ⊢[PRAAx] neg (digit q o (rem N q) ≐ zero)) :
    Γ ⊢[PRAAx] sample q o c N ≐ rootSample c (totientT q) (monus (digit q o (rem N q)) one) := by
  let d := digit q o (rem N q)
  let R := rootSample c (totientT q) (monus d one)
  have bit : Γ ⊢[PRAAx] nonzeroT d ≐ one := by
    unfold nonzeroT
    ipra_rw [eqb_of_ne hd, monus_zero]
  exact (raw_sample q o c N hq ho).eqTrans ((qmul_congr (nat_congr bit) (.eqRefl R)).eqTrans
    ((qmul_commutative qone R).eqTrans (qmul_one_right R (rootSample_canonical _ _ _))))

private theorem point_zero (q o r : PTm n) (hd : Γ ⊢[PRAAx] digit q o r ≐ zero) :
    Γ ⊢[PRAAx] signedPoint q o r ≐ qzero := by
  ipra_rcases signs_zero hd as ⟨h1, h2⟩
  unfold signedPoint
  ipra_rw [h1, h2, nat_zero]
  exact qsub_self _

private theorem point_one (q o r : PTm n) (hd : Γ ⊢[PRAAx] digit q o r ≐ one) :
    Γ ⊢[PRAAx] signedPoint q o r ≐ qone := by
  ipra_rcases signs_one hd as ⟨h1, h2⟩
  unfold signedPoint
  ipra_rw [h1, h2, nat_zero]
  exact qsub_zero_right _ qone_canonical

private theorem point_negative (q o r : PTm n) (h0 : Γ ⊢[PRAAx] neg (digit q o r ≐ zero))
    (h1 : Γ ⊢[PRAAx] neg (digit q o r ≐ one)) : Γ ⊢[PRAAx] signedPoint q o r ≐ qnegative qone := by
  ipra_rcases signs_negative h0 h1 as ⟨ha, hb⟩
  unfold signedPoint
  ipra_rw [ha, hb, nat_zero]
  exact qzero_add _ (qnegative_canonical _)

/-- The compiled sign at a visible digit is exactly one or minus one. -/
theorem visible_sign (q o r : PTm n) (h : Γ ⊢[PRAAx] neg (digit q o r ≐ zero)) :
    Γ ⊢[PRAAx] signedPoint q o r ≐ qone ⋎ signedPoint q o r ≐ qnegative qone :=
  .orE (eq_or_ne (digit q o r) one) (.orI₁ (point_one q o r Prf.hyp0))
    (.orI₂ (point_negative q o r h.wk Prf.hyp0))

/-- A zero or half-turn exponent at the queried residue suffices for
the original sample to agree with the compiled real sign. -/
theorem sample_near_signed_of_exponent (q o c N s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (phase : let e := monus (digit q o (rem N q)) one
      Γ ⊢[PRAAx] e ≐ zero ⋎ e+e ≐ totientT q)
    (hc : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) :
    Γ ⊢[PRAAx] distanceBounded (sample q o c N) (signedPoint q o (rem N q)) one (unit s) := by
  let r := rem N q
  let d := digit q o r
  let H := totientT q
  let e := monus d one
  have hH : Γ ⊢[PRAAx] le one H := Common.one_le_of_pos (AnalyticNumberTheory.Order.phi_pos hq)
  have hD := unit_positive (Γ := Γ) s
  have hr := rem_lt' hq N
  ipra_rcases eq_or_ne d zero as hz | n0 with [hq, ho, phase, hc, hH, hD, hr]
  · have bit := (congrMonus (.eqRefl (one : PTm n)) (eqb_of_eq hz)).eqTrans (monus_self one)
    have zeroRead := (raw_sample q o c N hq ho).eqTrans
      ((qmul_congr (nat_congr bit) (.eqRefl _)).eqTrans ((qmul_congr nat_zero (.eqRefl _)).eqTrans (qmul_zero_left _)))
    exact distance_radius_mono_same hD (zero_le _)
      (distance_congr zeroRead.eqSymm (point_zero q o r hz).eqSymm (.eqRefl _) (.eqRefl _)
        (distance_refl_zero qzero (unit s) hD))
  · have root := visible_root q o c N hq ho n0
    ipra_rcases eq_or_ne d one as h1 | n1 with [hq, ho, phase, hc, hH, hD, hr, n0, root]
    · let Δ := (d ≐ one) :: neg (d ≐ zero) :: Γ
      have e0 := (congrMonus h1 (.eqRefl (one : PTm n))).eqTrans (monus_self one)
      have read : Δ ⊢[PRAAx] rootSample c H e ≐ rootSample c H zero := by
        ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3) with [.eqRefl c, .eqRefl H, e0]
          using [subst_rootSample]
      have z := root.eqTrans (read.eqTrans (root_at_zero c H hH))
      exact distance_radius_mono_same hD (zero_le _)
        (distance_congr z.eqSymm (point_one q o r h1).eqSymm (.eqRefl _) (.eqRefl _)
          (distance_refl_zero qone (unit s) hD))
    · have imposs : neg (d ≐ one) :: neg (d ≐ zero) :: Γ ⊢[PRAAx] neg (e ≐ zero) := by
        ipra_enter [he0] with [n0, n1]
        exact n1.impE ((eq_monus_one_add_one n0).eqTrans (by ipra_rw! [he0]))
      have half : neg (d ≐ one) :: neg (d ≐ zero) :: Γ ⊢[PRAAx] e+e ≐ H := by
        ipra_tauto with [phase, imposs]
      have he := OrderTactics.one_le_of_ne_zero imposs
      exact distance_congr root.eqSymm (point_negative q o r n0 n1).eqSymm (.eqRefl _) (.eqRefl _)
        (half_turn_near_negative_one c H e s hH he (exponent_bound q o r hq ho hr) half hc)

/-- Every original generated real sample agrees with its real sign up
to the chosen dyadic error. -/
theorem sample_near_signed (q o c N s : PTm n) (hq : Γ ⊢[PRAAx] q ≐ succ (pred q))
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hh : Γ ⊢[PRAAx] squarePrincipal q o)
    (hc : Γ ⊢[PRAAx] le (halfTurnClock (totientT q) s) c) :
    Γ ⊢[PRAAx] distanceBounded (sample q o c N) (signedPoint q o (rem N q)) one (unit s) :=
  sample_near_signed_of_exponent q o c N s hq ho
    (digit_exponent q o (rem N q) hq ho (rem_lt' hq N) hh) hc

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GeneratedRealCharacterSample
