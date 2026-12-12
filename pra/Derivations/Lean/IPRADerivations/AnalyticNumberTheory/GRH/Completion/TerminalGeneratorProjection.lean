import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGeneratorMixed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceFamily

/-! Transfer trace estimates through the literal source products and
sums. A single root query and one embedding label are shared by all
the factors of a projection. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den norm_from_distance_same)
open GaussianRationalFiniteSum renaming sum → gsum
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded bounded)
open GaussianRationalPowerDifference (product_difference bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product_one bounded_product_one_left bounded_product_one_right)
open GaussianRationalSeparatedDeflation (separation)
open TerminalGeneratorMixed (targets mixed at_sample)
open TerminalGeneratorHankel (images close)
open TerminalGeneratorRank (denominator)
open TerminalGeneratorReadback (charge)
open TerminalTraceEvaluation (sample)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def query (A m H Q D i z R : PTm n) :=
  length A ≐ m ⋏ le one H ⋏ le one Q ⋏ images A m H ⋏ separation A Q ⋏
    le (denominator m H Q) D ⋏ close A m D ⋏ lt i m ⋏ le one R ⋏ le R D ⋏
    distanceBounded z (entry A i) one R

def source (A m D B U : PTm n) := le one (fstT U) ⋏ images (targets U m) m B ⋏ mixed A U m D
def target (U m i : PTm n) := entry (targets U m) i
def approx (x y E B R : PTm n) := distanceBounded x y E R ⋏ bounded y B one
def error (E F B C : PTm n) := E*(F+C)+B*F

ipra_subst query
ipra_subst source
ipra_subst target
ipra_subst approx
ipra_subst error

theorem controls {A m H Q D i z R : PTm n} (h : Γ ⊢[PRAAx] query A m H Q D i z R) :
    Γ ⊢[PRAAx] le one m ⋏ le one R := by
  have t := h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  exact .andI (le_trans (Common.one_le_succ _) t.andE₁) t.andE₂.andE₁

theorem transport {x y x' y' E B R : PTm n} (a : Γ ⊢[PRAAx] x' ≐ x)
    (b : Γ ⊢[PRAAx] y' ≐ y) (h : Γ ⊢[PRAAx] approx x y E B R) :
    Γ ⊢[PRAAx] approx x' y' E B R :=
  .andI (distance_congr a.eqSymm b.eqSymm (.eqRefl _) (.eqRefl _) h.andE₁)
    (bound_congr b.eqSymm (.eqRefl _) (.eqRefl _) h.andE₂)

theorem read {A m H Q D i z R U B x : PTm n} (h : Γ ⊢[PRAAx] query A m H Q D i z R)
    (s : Γ ⊢[PRAAx] source A m D B U) (e : Γ ⊢[PRAAx] x ≐ sample A m U z) :
    Γ ⊢[PRAAx] approx x (target U m i) (charge m H Q B) B R := by
  unfold query at h
  ipra_rcases h as ⟨ha,hH,hQ,a,sep,pay,ok,hi,hR,hr,near⟩
  have hv := s.andE₂.andE₁
  ipra_specialize hv at i as b with [hi] using [images]
  exact transport e (.eqRefl _) (.andI
    (at_sample _ _ _ _ _ _ _ _ _ _ ha hH hQ a sep pay ok s.andE₁ hv s.andE₂.andE₂ hi hR hr near) b)

theorem multiply {x y u v E F B C R : PTm n} (hR : Γ ⊢[PRAAx] le one R)
    (a : Γ ⊢[PRAAx] approx x y E B R) (b : Γ ⊢[PRAAx] approx u v F C R) :
    Γ ⊢[PRAAx] approx (qmul x u) (qmul y v) (error E F B C) (B*C) R := by
  have t := norm_from_distance_same (le_refl one)
    (distance_radius_mono_den (le_refl one) hR b.andE₁) b.andE₂
  exact .andI (bound_congr (product_difference _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hR (bounded_product_one_right hR a.andE₁ t)
      (bounded_product_one_left hR a.andE₂ b.andE₁))) (bounded_product_one a.andE₂ b.andE₂)

theorem accumulate (f g : PTm 2) (x y k E B R : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶
      approx (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))
        (Syn.shift E) (Syn.shift B) (Syn.shift R))) :
    Γ ⊢[PRAAx] approx (gsum f k x) (gsum g k y) (k*E) (k*B) R := by
  refine .andI ?_ ?_
  · ipra_qsum_dist E R [hi] with [hR]
    exact (h.allOpen.wk.impE hi).andE₁
  · ipra_qsum_bound B one [hi]
    exact (h.allOpen.wk.impE hi).andE₂

#print axioms read
#print axioms multiply
#print axioms accumulate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGeneratorProjection
