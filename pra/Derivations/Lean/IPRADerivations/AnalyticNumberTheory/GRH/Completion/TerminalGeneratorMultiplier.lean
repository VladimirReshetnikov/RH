import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorSchedule

/-! Transport one scalar multiplier from its labelled images to the
computed samples of the monic polynomial. The unscaled matrix rows
are the actual width-one rows of the recovered element. A strict
gap between the two radii absorbs the trace and evaluation errors. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 5500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMultiplier

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianPolynomialMonicCompanion (values_length)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalHorner (hornerF horner_congr_entries)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianReconstructionRoots (distance_triangle distance_zero_iff)
open GaussianScalarListedDiagonal (listBody)
open RationalMonicEmbeddingDiagonal (sampledValues sampled_value_at)
open RationalPolynomialGaussianEmbedding (coefficients_length coefficient_lookup)
open TerminalCrossScalar (rows)
open TerminalGeneratorProjection (source target query read)
open TerminalGeneratorReadback (charge)
open TerminalGeneratorSide (generator cover hit)
open TerminalTraceEvaluation (sample)
open TerminalTraceGenerator (element)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def caps (P m U V : PTm n) := Fm.all (lt (var 0) (Syn.shift m) ⟶
  bounded (target (Syn.shift P) (Syn.shift m) (var 0)) (Syn.shift U) (Syn.shift V))

def witness (A P m D B U₀ V₀ U V : PTm n) :=
  source A m D B P ⋏ caps P m U₀ V₀ ⋏ le one V₀ ⋏ lt (U₀*V) (U*V₀)

def price (m H Q B V₀ V : PTm n) := charge m H Q B * V₀ * V

def column (A P m : PTm n) := rows (element A m P) m

ipra_subst caps [Syn.subst_shift,Syn.shift_subst]
ipra_subst witness
ipra_subst price
ipra_subst column

theorem readback (A P m Z j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] entry (sampledValues (column A P m) m Z) j ≐ sample A m P (entry Z j) := by
  refine (sampled_value_at _ _ _ _ hj).eqTrans ?_
  refine (congrAp3 hornerF (values_length _ _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_congr_entries _ _ _ m m ?_ (le_refl _)).eqTrans
      (congrAp3 hornerF (coefficients_length _ _).eqSymm (.eqRefl _) (.eqRefl _)))
  ipra_enter [hi]
  exact (TerminalCrossScalar.read _ _ _ hi).eqTrans (coefficient_lookup _ _ _ hi).eqSymm

theorem absorb (x y E R U₀ V₀ U V : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (h₀ : Γ ⊢[PRAAx] le one V₀) (hv : Γ ⊢[PRAAx] le one V)
    (gap : Γ ⊢[PRAAx] lt (U₀*V) (U*V₀)) (pay : Γ ⊢[PRAAx] le (E*V₀*V) R)
    (d : Γ ⊢[PRAAx] distanceBounded x y E R) (b : Γ ⊢[PRAAx] bounded y U₀ V₀) :
    Γ ⊢[PRAAx] bounded x U V := by
  have t := distance_triangle _ _ _ _ _ _ _ hR h₀ d ((distance_zero_iff _ _ _ h₀).iffMpr b)
  refine (distance_zero_iff _ _ _ hv).iffMp
    (distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul _ _ hR h₀) hv ?_ t)
  ipra_le 𝔞 R*sl gap + sl pay

theorem at_label (A P m H Q D R B U₀ V₀ U V z i : PTm n)
    (h : Γ ⊢[PRAAx] generator A m H Q D R) (hR : Γ ⊢[PRAAx] le one R)
    (hv : Γ ⊢[PRAAx] le one V) (p : Γ ⊢[PRAAx] le (price m H Q B V₀ V) R)
    (w : Γ ⊢[PRAAx] witness A P m D B U₀ V₀ U V) (hi : Γ ⊢[PRAAx] lt i m)
    (near : Γ ⊢[PRAAx] distanceBounded z (entry A i) one R) :
    Γ ⊢[PRAAx] bounded (sample A m P z) U V := by
  unfold generator at h
  ipra_rcases h as ⟨ha,hH,hQ,a,sep,pay,ok,hr⟩
  have q : Γ ⊢[PRAAx] query A m H Q D i z R := by
    unfold query
    ipra_split! <;> assumption
  have t := read q w.andE₁ (.eqRefl _)
  have c := w.andE₂.andE₁
  ipra_specialize c at i as b with [hi] using [caps]
  exact absorb _ _ _ _ _ _ _ _ hR w.andE₂.andE₂.andE₁ hv w.andE₂.andE₂.andE₂ p t.andE₁ b

theorem at_sample (A P m H Q D R B U₀ V₀ U V Z j : PTm n)
    (h : Γ ⊢[PRAAx] generator A m H Q D R) (hR : Γ ⊢[PRAAx] le one R)
    (hv : Γ ⊢[PRAAx] le one V) (p : Γ ⊢[PRAAx] le (price m H Q B V₀ V) R)
    (w : Γ ⊢[PRAAx] witness A P m D B U₀ V₀ U V) (hj : Γ ⊢[PRAAx] lt j m)
    (found : Γ ⊢[PRAAx] hit A m (entry Z j) R) :
    Γ ⊢[PRAAx] bounded (entry (sampledValues (column A P m) m Z) j) U V := by
  refine GaussianRationalReciprocal.bound_congr (readback A P m Z j hj).eqSymm
    (.eqRefl _) (.eqRefl _) ?_
  unfold hit at found
  ipra_obtain point := found with [h,hR,hv,p,w]
  exact at_label _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hR hv p w point.andE₁ point.andE₂

theorem samples (A P m H Q D R B U₀ V₀ U V Z t : PTm n)
    (h : Γ ⊢[PRAAx] generator A m H Q D R) (hR : Γ ⊢[PRAAx] le one R)
    (hv : Γ ⊢[PRAAx] le one V) (p : Γ ⊢[PRAAx] le (price m H Q B V₀ V) R)
    (w : Γ ⊢[PRAAx] witness A P m D B U₀ V₀ U V) (cov : Γ ⊢[PRAAx] cover A m Z R) :
    Γ ⊢[PRAAx] factorsBounded listBody m (sampledValues (column A P m) m Z)
      (U*unit t + zero*V) (V*unit t) := by
  unfold factorsBounded
  ipra_enter [hj] with [h,hR,hv,p,w]
  ipra_scope j sh Δ shifting [t,V]
  have b := at_sample _ _ _ _ _ _ _ _ _ _ _ _ _ _ h hR hv p w hj (cov.allOpen.wk.impE hj)
  simp only [inst2,listBody,Foundations.MasterCertificate.subst_entry,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  exact bounded_radius_mono _ _ _ _ _ hv (Common.one_le_mul V' _ hv (unit_positive t'))
    (le_congr (.eqRefl _) (by ipra_ring) (le_refl _)) b

#print axioms readback
#print axioms at_label
#print axioms samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorMultiplier
