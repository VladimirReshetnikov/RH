import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Polynomials.Products.RationalConvolutionWindow
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction

/-! # Multiply a finite family of rational polynomials through a fixed degree

Every step uses only the coefficients through degree N of each input.
The empty product has a full buffer with zeros after the constant term. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalTupleProduct

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open GaussianRationalMonicReduction (singleton)
open RationalGaussianEmbedding (scalarOne)
open RationalPolynomialBuffersGaussianEmbedding (padded subst_padded)
open RationalPolynomialProductGaussianEmbedding (product subst_product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def unitBody : PTm 2 := padded (singleton scalarOne) one (var 0)

def unit (N : PTm n) := sequence unitBody (succ N) zero
ipra_subst unit [subst_sequence]

theorem unit_at (N i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] entry (unit N) i ≐ padded (singleton scalarOne) one i := by
  refine (sequence_decode unitBody (Common.lt_succ_of_le hi)).eqTrans ?_
  ipra_eval [unitBody,subst_padded,GaussianRationalMonicReduction.subst_singleton]

private def start : PTm 1 := unit (fstT (var 0))
private def step (f : PTm 2) : PTm 3 :=
  product (var 1) (inst2 f (var 0) (sndT (var 2))) (fstT (var 2)) (fstT (var 2))

def fold (f : PTm 2) (N L x : PTm n) := ap2 (rec2 start (step f)) L (pairT N x)
ipra_subst fold [subst_ap2]

theorem fold_zero (f : PTm 2) (N x : PTm n) :
    Γ ⊢[PRAAx] fold f N zero x ≐ unit N := by
  refine (rec2_zero start (step f) _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 start (pairT N x) ≐ _
  ipra_eval [inst1,start,subst_unit]

theorem fold_succ (f : PTm 2) (N L x : PTm n) :
    Γ ⊢[PRAAx] fold f N (succ L) x ≐ product (fold f N L x) (inst2 f L x) N N := by
  refine (rec2_succ start (step f) L _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 (step f) L (fold f N L x) (pairT N x) ≐ _
  ipra_eval [step,subst_product,subst_inst2]
  change Γ ⊢[PRAAx] product (fold f N L x) (inst2 f L (sndT (pairT N x))) N N ≐ _
  ipra_congr (product (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl (fold f N L x),congrInst2 f (.eqRefl L) (snd_pair N x),.eqRefl N,.eqRefl N]

#print axioms unit_at
#print axioms fold_zero
#print axioms fold_succ

end LeanProofs.IPRA.Analysis.RationalTupleProduct
