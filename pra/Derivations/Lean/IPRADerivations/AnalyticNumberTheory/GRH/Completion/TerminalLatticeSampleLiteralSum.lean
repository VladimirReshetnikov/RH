import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleLiteralPacket

/-! Evaluate the actual group sum for a direct packet. Only its
first summand survives. The resulting value is the normalized
coefficient independently of the number of group rows. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalMatrixFiniteSums (delta_body_at deltaSum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianTranslatedNonconstant (recode)
open TerminalGeneratorCoordinate (directTerm direct_term_at)
open TerminalGeneratorProjection (subst_target)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (F m L N u i H k G p j y : PTm n)

theorem literal_term (t : PTm n) (hi : Γ ⊢[PRAAx] lt i m)
    (hn : Γ ⊢[PRAAx] le one N) (ht : Γ ⊢[PRAAx] lt t G) (hy : Γ ⊢[PRAAx] lt y k)
    (h : Γ ⊢[PRAAx] fitsLiteral N (cell H (k*p+y) j)) :
    let W := pool F m (library L m N) u
    let U := direct W (literalPacket L H k G p j) k G
    Γ ⊢[PRAAx] directTerm U m i y t ≐ qmul (delta zero t) (cell H (k*p+y) j) := by
  intro W U
  unfold directTerm U
  ipra_rw [read_pointer W L H k G p j t y ht hy,read_weight W L H k G p j t ht]
    using [subst_target,GaussianRationalHorner.subst_qmul]
  exact (GaussianRationalSyntheticDivision.qmul_congr (pointer_value _ _ _ _ _ _ _ hi h)
    (unit_value _ _ _ _ _ _ _ hi hn)).eqTrans
    ((qmul_recode_left _ _).eqTrans (qmul_commutative _ _))

theorem literal_sum (hi : Γ ⊢[PRAAx] lt i m)
    (hn : Γ ⊢[PRAAx] le one N) (hg : Γ ⊢[PRAAx] le one G) (hy : Γ ⊢[PRAAx] lt y k)
    (h : Γ ⊢[PRAAx] fitsLiteral N (cell H (k*p+y) j)) :
    let W := pool F m (library L m N) u
    let U := direct W (literalPacket L H k G p j) k G
    Γ ⊢[PRAAx] TerminalGeneratorCoordinate.direct U m i y G ≐ recode (cell H (k*p+y) j) := by
  intro W U
  let a := cell H (k*p+y) j
  have sum : Γ ⊢[PRAAx] deltaSum (var 1) G zero a ≐ recode a :=
    GaussianRationalMatrixFiniteSums.sum_delta (var 1) G zero a hg
  refine Prf.eqTrans ?_ sum
  unfold TerminalGeneratorCoordinate.direct deltaSum
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [ht] with [hi,hn,hy,h] using [U,W,a,TerminalGeneratorCoordinate.subst_data,subst_direct,
    subst_pool,subst_library,subst_literalPacket,subst_fitsLiteral,subst_cell]
  ipra_scope t sh Δ shifting [F,m,L,N,u,i,H,k,G,p,j,y]
  exact (direct_term_at _ _ _ _ _).eqTrans
    ((literal_term F' m' L' N' u' i' H' k' G' p' j' y' t hi hn ht hy h).eqTrans
      (delta_body_at (var 1) zero t (cell H' (k'*p'+y') j')).eqSymm)

#print axioms literal_term
#print axioms literal_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
