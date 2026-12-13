import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePairCertified

/-! A library which is already closed under the conjugating
endomorphism needs no extension. Equality of the embedded
coefficient lists suffices, so the rational codes stored at the
two addresses need not use the same normalization. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalConjugation (point point_congr)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalMonicReduction (evaluate_congr)
open TerminalContext (Uses Consistent close)
open PrimeRemainderPairedSourceConfiguration (Inputs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matchAt (F C L m j k : PTm n) :=
  coeffs (entry L k) m ≐ coeffs (partner F C (entry L j) m) m

def fullCost (F C L m R : PTm n) :=
  let d := budget F C L m R
  d + mesh F C m d

ipra_subst matchAt [subst_coeffs,subst_partner]
ipra_subst fullCost [subst_budget,subst_mesh]

theorem matched (F C L m N u i R j k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (rank : Γ ⊢[PRAAx] TerminalEulerRank.test F m)
    (hR : Γ ⊢[PRAAx] le one R) (hu : Γ ⊢[PRAAx] le (fullCost F C L m R) u)
    (h : Γ ⊢[PRAAx] certified F C m i)
    (hj : Γ ⊢[PRAAx] lt j (length L)) (hk : Γ ⊢[PRAAx] lt k (length L))
    (e : Γ ⊢[PRAAx] matchAt F C L m j k) :
    let W := pool F m (library L m N) u
    Γ ⊢[PRAAx] lt k (succ (fstT W)) ⋏
      distanceBounded (point (evaluation W m i k)) (evaluation W m i j) one R := by
  have c := arbitrary_precision F C m u i (budget F C L m R) hi rank h (Common.one_le_succ _)
    (le_trans (le_add_left _ _) hu)
  have b := (at_entry F C L m u i R j hi rank hR (le_trans (le_add_right _ _) hu) c hj).andE₁
  exact to_pool F L m N u i R j k _ _ hi hj hk (.eqRefl _) (.eqRefl _)
    (distance_congr (point_congr (evaluate_congr e.eqSymm (.eqRefl _))) (.eqRefl _) (.eqRefl _) (.eqRefl _) b)

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

theorem closed_partners (p : OrbitSample s t) (C : PTm 1) (max : Maximal Consistent Ω)
    (hi : lt p.i p.a.degree ∈ Ω) (field : fieldInput p.data p.L p.r ∈ Ω)
    (h : certified p.a.generator C p.a.degree p.i ∈ Ω)
    (hu : le (fullCost p.a.generator C p.L₀ p.a.degree p.den) p.u ∈ Ω)
    (links : ∀ j : PTm 1, lt j (length p.L₀) ∈ Ω →
      ∃ k : PTm 1, lt k (length p.L₀) ∈ Ω ∧ matchAt p.a.generator C p.L₀ p.a.degree j k ∈ Ω) :
    p.partners Ω := by
  intro j hj
  obtain ⟨k,hk,e⟩ := links j hj
  let Δ := [lt p.i p.a.degree, fieldInput p.data p.L p.r,
    certified p.a.generator C p.a.degree p.i, le (fullCost p.a.generator C p.L₀ p.a.degree p.den) p.u,
    lt j (length p.L₀), lt k (length p.L₀), matchAt p.a.generator C p.L₀ p.a.degree j k]
  have use : Uses Ω Δ := by simp [Uses,Δ,hi,field,h,hu,hj,hk,e]
  have get (a : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get a := .hyp (List.get_mem _ _)
  have rank := (source_of_field p.data p.L p.r (get 1)).andE₂.andE₂
  have d : Δ ⊢[PRAAx] le one p.den :=
    paired_positive p.B p.a.group p.a.support p.prec
      (le_trans (Common.one_le_succ _) (le_add_right _ _))
  have a := matched p.a.generator C p.L₀ p.a.degree p.N p.u p.i p.den j k
    (get 0) rank d (get 3) (get 2) (get 4) (get 5) (get 6)
  exact ⟨k,close max use a.andE₁,close max use a.andE₂⟩

#print axioms matched
#print axioms closed_partners

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.Pairing
