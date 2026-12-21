import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceRecovery
import IPRADerivations.Analysis.RationalArithmetic.Grids.GaussianRationalNearestInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! Sample the signed trace list at labelled conjugates. In row j
the first coordinate approximates the j-th image of the primitive
element and the second approximates the same image of the integral
source value. A common mesh controls all summands. -/

set_option autoImplicit false
set_option maxHeartbeats 380000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRounding

export LeanProofs.IPRA.Analysis.GaussianRationalNearestInteger
  (rounded nearest subst_rounded subst_nearest half exact_integer quarter)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceRounding

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceSamples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalFiniteSum renaming sum → gsum
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference
  (product_difference budget bounded_sum_same power_distance_bound bounded_power_integer)
open GaussianRationalReciprocal (power bounded_product bound_congr)
open RationalGaussianEmbedding (embed)
open RationalIntegerNormalization (normalize)
open TerminalTraceRecovery (signed)
open TerminalTraceRounding (nearest quarter)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term (u i : PTm n) := qmul (power (fstT u) i) (sndT u)

def body : PTm 2 := term (entry (fstT (var 1)) (var 0)) (sndT (var 1))
def total (U m i : PTm n) := gsum body m (pairT U i)

def packed (x : PTm n) := pairT (nearest x).pos (nearest x).neg
def sampleBody : PTm 2 := packed (total (fstT (var 1)) (sndT (var 1)) (var 0))
def samples (U m L : PTm n) := sequence sampleBody L (pairT U m)

def near (u v R S B : PTm n) :=
  bounded (fstT u) R one ⋏ bounded (fstT v) R one ⋏ bounded (sndT u) S one ⋏
    distanceBounded (fstT u) (fstT v) one B ⋏ distanceBounded (sndT u) (sndT v) one B

def close (U V m R S B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ near (entry (Syn.shift U) (var 0))
    (entry (Syn.shift V) (var 0)) (Syn.shift R) (Syn.shift S) (Syn.shift B))

def cost (R S i : PTm n) := budget R one i*S + pw R i
def mesh (m R S i : PTm n) := num 8*(m*cost R S i)

ipra_subst term
ipra_subst total
ipra_subst packed
ipra_subst samples
ipra_subst near
ipra_subst close [Syn.subst_shift,Syn.shift_subst]
ipra_subst cost
ipra_subst mesh

theorem body_at (U i j : PTm n) :
    Γ ⊢[PRAAx] inst2 body j (pairT U i) ≐ term (entry U j) i := by
  ipra_eval [body]

theorem term_bound (u v R S B i : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] near u v R S B) :
    Γ ⊢[PRAAx] distanceBounded (term u i) (term v i) (cost R S i) B := by
  unfold near at h
  ipra_rcases h as ⟨hu,hv,hs,ha,hv'⟩
  have p := power_distance_bound _ _ _ _ _ i hB hu hv ha
  have t := bounded_power_integer _ _ i hv
  refine bound_congr (product_difference _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ hB ?_ ?_)
  · exact bound_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (bounded_product _ _ _ _ _ _ hB (le_refl one) p hs)
  · exact bound_congr (.eqRefl _) (by ipra_ring) (one_mul B)
      (bounded_product _ _ _ _ _ _ (le_refl one) hB t hv')

theorem total_bound (U V m R S B i : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] close U V m R S B) :
    Γ ⊢[PRAAx] distanceBounded (total U m i) (total V m i) (m*cost R S i) B := by
  unfold total
  ipra_qsum_dist (cost R S i) B [hj] with [h,hB]
  ipra_scope j sh Δ shifting [U,V,i]
  ipra_specialize h at j as e with [hj] using [close]
  exact distance_congr (body_at U' i' j).eqSymm (body_at V' i' j).eqSymm (.eqRefl _) (.eqRefl _)
    (term_bound _ _ _ _ _ i' hB e)

theorem at_sample (U m L i : PTm n) (hi : Γ ⊢[PRAAx] lt i L) :
    Γ ⊢[PRAAx] ZT.eq (signed (samples U m L) i) (nearest (total U m i)) := by
  have e : Γ ⊢[PRAAx] entry (samples U m L) i ≐ packed (total U m i) := by
    refine (sequence_decode sampleBody (x := pairT U m) hi).eqTrans ?_
    ipra_eval [sampleBody]
  unfold packed at e
  unfold signed
  exact (congrAdd e.fstE (.eqRefl _)).eqTrans (congrAdd (.eqRefl _) e.sndE.eqSymm)

theorem exact_trace (U V m L R S B i : PTm n) (a : ZT n)
    (hi : Γ ⊢[PRAAx] lt i L) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] close U V m R S B) (pay : Γ ⊢[PRAAx] le (mesh m R S i) B)
    (w : Γ ⊢[PRAAx] distanceBounded (total V m i) (embed (normalize a one)) one (num 8)) :
    Γ ⊢[PRAAx] ZT.eq (signed (samples U m L) i) a := by
  have e := total_bound U V m R S B i hB h
  have h8 : Γ ⊢[PRAAx] le one (num 8) := by ipra_pos
  have p := distance_radius_mono _ _ _ _ one (num 8) hB h8
    (le_congr (mul_comm _ _) (one_mul B).eqSymm pay) e
  have q := distance_triangle_same _ _ _ _ _ _ h8 p w
  have u := quarter (total U m i) a
    (distance_radius_mono _ _ _ _ _ _ h8 (by ipra_pos) (by ipra_le 0) q)
  exact ZT.derive (Eq.trans (ZT.toZ_eq (at_sample U m L i hi)) (ZT.toZ_eq u))

#print axioms exact_trace

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceSamples
