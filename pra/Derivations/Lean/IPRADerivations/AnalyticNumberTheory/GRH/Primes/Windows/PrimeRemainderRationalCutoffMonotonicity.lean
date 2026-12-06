import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Names.LogisticName
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.SumOrder

/-! The original nonnegative prime coefficients give monotone
smoothing on fractional cutoffs under the ordinary cross order. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalCutoffMonotonicity

open_ipra
open LeanProofs.IPRA.Analysis
open LogisticName (monus_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At a fractional cutoff `a/b`, the kernel for a fixed index `i` is
`(a-b*i)_+/a`. The comparison keeps both actual denominators. -/
theorem kernel_cross_order (a b c d i : PTm n) (h : Γ ⊢[PRAAx] le (a*d) (c*b)) :
    Γ ⊢[PRAAx] le (c*monus a (b*i)) (a*monus c (d*i)) := by
  have compare : Γ ⊢[PRAAx] le (a*(d*i)) (c*(b*i)) :=
    le_congr (mul_assoc a d i) (mul_assoc c b i) (mul_le_mul_right i h)
  have correct := le_trans (Common.le_add_monus (a*c) (a*(d*i)))
    (add_le_add_right (monus (a*c) (a*(d*i))) compare)
  have difference : Γ ⊢[PRAAx] le (monus (c*a) (c*(b*i))) (monus (a*c) (a*(d*i))) :=
    Order.monus_le_of_le_add (le_congr (mul_comm a c) (.eqRefl _) correct)
  exact le_congr (monus_scale a (b*i) c) (monus_scale c (d*i) a) difference

def parameters (c a b x : PTm n) : PTm n := pairT (pairT c (pairT a b)) x
ipra_subst parameters

/-- The weight can be the original finite harmonic and factorial-cleared
coefficient. The outer scale is used for the literal cross comparison. -/
def body (weight : PTm 2) : PTm 2 :=
  let q := var 1
  let z := fstT q
  let k := sndT z
  let i := var 0
  fstT z*(inst2 weight i (sndT q)*monus (fstT k) (sndT k*i))

def numerator (weight : PTm 2) (N a b x : PTm n) : PTm n :=
  ap2 (sumF (body weight)) N (parameters one a b x)

/-- Read the original arithmetic coefficient unchanged in each row. -/
theorem body_at (weight : PTm 2) (i c a b x : PTm n) :
    Γ ⊢[PRAAx] inst2 (body weight) i (parameters c a b x) ≐
      c*(inst2 weight i x*monus a (b*i)) := by
  let p := pairT c (pairT a b)
  let q := parameters c a b x
  change Γ ⊢[PRAAx] Syn.subst ![i,q] (body weight) ≐ _
  simp only [body,PTm.subst_mul,PTm.subst_monus,subst_fstT,subst_sndT,subst_inst2,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have w : Γ ⊢[PRAAx] inst2 weight i (sndT q) ≐ inst2 weight i x := congrInst2 weight (.eqRefl _) (snd_pair _ _)
  have cRead := (congrFst (fst_pair (Γ := Γ) p x)).eqTrans (fst_pair _ _)
  have ab := (congrSnd (fst_pair (Γ := Γ) p x)).eqTrans (snd_pair _ _)
  have aRead := (congrFst ab).eqTrans (fst_pair _ _)
  have bRead := (congrSnd ab).eqTrans (snd_pair _ _)
  exact congrMul cRead (congrMul w (congrMonus aRead (congrMul bRead (.eqRefl _))))

/-- Pull the numerical cross factor outside the actual finite fold. -/
theorem scaled_sum (weight : PTm 2) (N c a b x : PTm n) :
    Γ ⊢[PRAAx] ap2 (sumF (body weight)) N (parameters c a b x) ≐
      c*numerator weight N a b x := by
  apply sum_scale_bounded
  ipra_enter [i] using [subst_inst2,subst_parameters,Syn.shift,one,PTm.subst_zero,PTm.subst_succ]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let E := inst2 weight (var 0) (Syn.shift x)*monus (Syn.shift a) (Syn.shift b*var 0)
  have keep : Δ ⊢[PRAAx] inst2 (body weight) (var 0) (parameters one (Syn.shift a) (Syn.shift b) (Syn.shift x)) ≐ E :=
    (body_at weight (var 0) one _ _ _).eqTrans (one_mul E)
  exact (body_at weight (var 0) (Syn.shift c) (Syn.shift a) (Syn.shift b) (Syn.shift x)).eqTrans
    (congrMul (.eqRefl _) keep.eqSymm)

/-- The full finite weighted smoothing is increasing after the
original factorial is cleared, without any restriction on the
indices near the fractional cutoff. -/
theorem smoothing_cross_order (weight : PTm 2) (N a b c d x : PTm n)
    (h : Γ ⊢[PRAAx] le (a*d) (c*b)) :
    Γ ⊢[PRAAx] le (c*numerator weight N a b x) (a*numerator weight N c d x) := by
  apply le_congr (scaled_sum weight N c a b x) (scaled_sum weight N a c d x)
  apply sum_le_params
  ipra_enter [i] with [h] using [subst_inst2,subst_parameters,PTm.subst_mul]
  let Δ := lt (var 0) (Syn.shift N) :: Γ.map Fm.shift
  let w := inst2 weight (var 0) (Syn.shift x)
  let P := monus (Syn.shift a) (Syn.shift b*var 0)
  let Q := monus (Syn.shift c) (Syn.shift d*var 0)
  have row := mul_le_mul_left w (kernel_cross_order (Γ := Δ) (Syn.shift a) (Syn.shift b) (Syn.shift c) (Syn.shift d) (var 0) h)
  have left : Δ ⊢[PRAAx] Syn.shift c*(w*P) ≐ w*(Syn.shift c*P) := by ipra_ring
  have right : Δ ⊢[PRAAx] Syn.shift a*(w*Q) ≐ w*(Syn.shift a*Q) := by ipra_ring
  exact le_congr ((body_at weight (var 0) (Syn.shift c) (Syn.shift a) (Syn.shift b) (Syn.shift x)).eqTrans left).eqSymm
    ((body_at weight (var 0) (Syn.shift a) (Syn.shift c) (Syn.shift d) (Syn.shift x)).eqTrans right).eqSymm row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalCutoffMonotonicity
