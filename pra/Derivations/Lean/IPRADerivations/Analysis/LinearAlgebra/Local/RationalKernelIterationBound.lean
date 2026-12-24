import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIterationMultiplier
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScaledUnit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeIdealBound

/-! # The iterated kernel contains the scaled unit

At each step with modulus p the multiplier is a member of the
current ideal. This preserves pe, so the index of the resulting
ideal divides p^d for every prefix. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight subst_weight)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N p i j X : PTm 1}

theorem Valid.layer_scaled_unit (h : b.Valid M x N) (hp : le one p ∈ theory M x)
    (hj : le j N ∈ theory M x) :
    latticeMem (b.layer p j) b.d (scaleMat (natCode p) b.e b.d one) ∈ theory M x := by
  have ie := ipra_fact [ord := h.ord] => integer_scale p ord.andE₂.andE₂.andE₁
  refine layer_member h.ord ie ?_
  intro i hi eq mem
  have inside := ipra_fact [hi,hj] => lt_of_lt_of_le hi hj
  have a := h.layer_full hp (ipra_fact [inside] => le_of_lt inside)
  exact ipra_fact [ord := h.ord,a,hp,it := h.left_integral inside,
    mt := h.layer_multiplier hp i inside eq,mem] => kernel_scaled_unit ord a hp it mt mem

theorem Valid.layer_weight_dvd (h : b.Valid M x N) (hp : le one p ∈ theory M x)
    (hj : le j N ∈ theory M x) : dvd (weight (b.layer p j) b.d) (pw p b.d) ∈ theory M x :=
  ipra_fact [ord := h.ord,a := h.layer_full hp hj,mem := h.layer_scaled_unit hp hj] =>
    ideal_weight_dvd_power ord a mem

#print axioms Valid.layer_scaled_unit
#print axioms Valid.layer_weight_dvd

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
