module

public import Gichev.Final.ArticleFinal

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Projective
open Filter Topology
open scoped ContDiff
variable {n : ℕ} {f g : Form}

/-- A real projective point is represented by its two unit lifts. -/
def anti (z : Sphere) : Sphere :=
  ⟨-z.val,by simp⟩

@[simp] lemma involutive (z : Sphere) : anti (anti z) = z :=
  Subtype.ext (neg_neg _)

lemma free (z : Sphere) : anti z ≠ z := by
  intro h
  have E : -z.val = z.val := congrArg Subtype.val h
  have s : (2:ℝ) • z.val = 0 := by
    rw [two_smul]; exact (congrArg (· + z.val) E.symm).trans (neg_add_cancel _)
  have z0 := (smul_eq_zero.mp s).resolve_left (by norm_num)
  have := z.property
  simp [z0] at this

lemma descends (hf : Harmonic n f) (hn : Even n) (z : Sphere) :
    value f (anti z) = value f z := by
  have H := hf.1.eval_smul (-1:ℝ) (EuclideanSpace.equiv (Fin 3) ℝ z.val)
  rw [hn.neg_one_pow,neg_one_smul,one_mul] at H
  simpa only [value,anti,map_neg] using H

lemma move (hf : Harmonic n f) (hn : Even n) (z : Sphere) :
    nodalLines f z ⊆ nodalLines f (anti z) := by
  rintro L ⟨γ,v,hγ,hv,d,u,rfl⟩
  refine ⟨fun t => anti (γ t),-v,congrArg anti hγ,neg_ne_zero.mpr hv,d.neg,?_,?_⟩
  · filter_upwards [u] with t ht
    exact ⟨ht.1.neg,(descends hf hn (γ t)).trans ht.2⟩
  rw [← neg_one_smul ℝ v,Submodule.span_singleton_smul_eq (by simp)]

theorem same_lines (hf : Harmonic n f) (hn : Even n) (z : Sphere) :
    nodalLines f (anti z) = nodalLines f z :=
  Set.Subset.antisymm (by simpa using move hf hn (anti z)) (move hf hn z)

def point (z : Sphere) : Set Sphere := {z,anti z}

@[simp] lemma same_point (z : Sphere) : point (anti z) = point z := by
  ext x
  simp [point,or_comm]

abbrev Zeros (f g : Form) := ↥(Set.range (fun z : SphereZero f g => point z.val))

end ForgetDB.Harmonics.Signed.Gichev.Projective
end
