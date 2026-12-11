import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaResidueClasses

/-! Exact unit reindexing of a finite Gauss sum built with the native
primitive twist coefficient and the actual sampled additive phase. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussPermutation

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalFiniteSum (sum sum_index_congr)
open LeanProofs.IPRA.Analysis.GaussianRationalHorner (qmul subst_qmul)
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum (mappedBody inst2_mappedBody)
open CharacterRootObservation (rootSample subst_rootSample)
open TwistThetaResidueClasses (nativeTwist subst_nativeTwist)
open UnitResiduePermutation (mulBody mul_body_at sum_permutation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def data (q o d c p k : PTm n) : PTm n :=
  pairT (pairT k (q*d)) (pairT (pairT q o) (pairT (pairT d c) p))

def multiplier : PTm 1 := fstT (fstT (var 0))
def modulus : PTm 1 := sndT (fstT (var 0))

def body : PTm 2 :=
  let x := var 1
  let r := var 0
  let t := sndT x
  let qo := fstT t
  let dc := fstT (sndT t)
  qmul (nativeTwist (fstT qo) (sndT qo) (fstT dc) (sndT dc) r)
    (rootSample (sndT (sndT t)) (inst1 modulus x) r)

private theorem multiplier_at (q o d c p k : PTm n) :
    Γ ⊢[PRAAx] inst1 multiplier (data q o d c p k) ≐ k := by
  simp only [inst1, multiplier, subst_fstT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [data]

private theorem modulus_at (q o d c p k : PTm n) :
    Γ ⊢[PRAAx] inst1 modulus (data q o d c p k) ≐ q*d := by
  simp only [inst1, modulus, subst_fstT, subst_sndT, Syn.subst_var, Matrix.cons_val_zero]
  ipra_pair_simp using [data]

theorem body_at (q o d c p k r : PTm n) :
    Γ ⊢[PRAAx] inst2 body r (data q o d c p k) ≐
      qmul (nativeTwist q o d c r) (rootSample p (q*d) r) := by
  let x := data q o d c p k
  let qo := fstT (sndT x)
  let dc := fstT (sndT (sndT x))
  have q' : Γ ⊢[PRAAx] fstT qo ≐ q := by ipra_pair_simp using [qo, x, data]
  have o' : Γ ⊢[PRAAx] sndT qo ≐ o := by ipra_pair_simp using [qo, x, data]
  have d' : Γ ⊢[PRAAx] fstT dc ≐ d := by ipra_pair_simp using [dc, x, data]
  have c' : Γ ⊢[PRAAx] sndT dc ≐ c := by ipra_pair_simp using [dc, x, data]
  have p' : Γ ⊢[PRAAx] sndT (sndT (sndT x)) ≐ p := by ipra_pair_simp using [x, data]
  change Γ ⊢[PRAAx] inst2 body r x ≐ _
  simp only [body, inst2, subst_nativeTwist, subst_rootSample, subst_qmul, subst_fstT, subst_sndT,
    subst_inst1, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  apply LeanProofs.IPRA.Analysis.GaussianRationalSyntheticDivision.qmul_congr
  · ipra_congr (nativeTwist (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [q', o', d', c', .eqRefl r]
  · ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [p', modulus_at q o d c p k, .eqRefl r]

def reindexedBody : PTm 2 := mappedBody body (mulBody multiplier modulus)

theorem reindexed_at (q o d c p k r : PTm n) :
    let a := rem (k*r) (q*d)
    Γ ⊢[PRAAx] inst2 reindexedBody r (data q o d c p k) ≐
      qmul (nativeTwist q o d c a) (rootSample p (q*d) a) := by
  intro a
  let x := data q o d c p k
  have index : Γ ⊢[PRAAx] inst2 (mulBody multiplier modulus) r x ≐ a := by
    rw [mul_body_at]
    exact congrAp2 remF (congrMul (multiplier_at q o d c p k) (.eqRefl r)) (modulus_at q o d c p k)
  change Γ ⊢[PRAAx] inst2 reindexedBody r x ≐ _
  rw [reindexedBody, inst2_mappedBody]
  exact (congrInst2 body index (.eqRefl x)).eqTrans (body_at q o d c p k a)

/-- Multiplication by any unit of the full twist modulus permutes the
finite Gauss summands exactly, with both sampling clocks unchanged. -/
theorem gauss_sum_unit_permutation (q o d c p k : PTm n)
    (hP : Γ ⊢[PRAAx] le two (q*d)) (hk : Γ ⊢[PRAAx] gcd k (q*d) ≐ one) :
    let x := data q o d c p k
    Γ ⊢[PRAAx] sum reindexedBody (q*d) x ≐ sum body (q*d) x := by
  intro x
  have hmod := modulus_at (Γ := Γ) q o d c p k
  have hmul := multiplier_at (Γ := Γ) q o d c p k
  have cg : Γ ⊢[PRAAx] gcd (inst1 multiplier x) (inst1 modulus x) ≐ gcd k (q*d) := by
    simpa only [inst2, LeanProofs.IPRA.AnalyticNumberTheory.SievePairSum.subst_gcd',
      Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one] using
      congrInst2 (gcd (var 0) (var 1) : PTm 2) hmul hmod
  exact (sum_index_congr reindexedBody hmod.eqSymm (.eqRefl x)).eqTrans
    ((sum_permutation body multiplier modulus x (le_congr (.eqRefl _) hmod.eqSymm hP) (cg.eqTrans hk)).eqTrans
      (sum_index_congr body hmod (.eqRefl x)))

#print axioms reindexed_at
#print axioms gauss_sum_unit_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussPermutation
