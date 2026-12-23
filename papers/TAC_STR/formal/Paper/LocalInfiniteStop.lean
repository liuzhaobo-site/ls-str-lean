import Paper.SourceLocalEntryThreshold

set_option autoImplicit false
open Real Filter MeasureTheory
open scoped BigOperators
namespace GramCov.LocalEnergy

theorem infinite_stop_increment_series (f g : ℕ→ℝ) (Bf Bg : ℝ)
    (hf : ∀j,0≤f j) (hg : ∀j,0≤g j)
    (hprefix : ∀T : ℕ,(∑j∈Finset.range (T-1),f j)≤Bf ∧ (∑j∈Finset.range (T-1),g j)≤Bg) :
    Summable f ∧ Summable g ∧ (∑'j,f j)≤Bf ∧ (∑'j,g j)≤Bg := by
  have hfp (N : ℕ) : (∑j∈Finset.range N,f j)≤Bf:=by simpa only [Nat.add_sub_cancel] using (hprefix (N+1)).1
  have hgp (N : ℕ) : (∑j∈Finset.range N,g j)≤Bg:=by simpa only [Nat.add_sub_cancel] using (hprefix (N+1)).2
  have hfs:=summable_of_sum_range_le hf hfp
  have hgs:=summable_of_sum_range_le hg hgp
  exact ⟨hfs,hgs,hfs.tsum_le_of_sum_range_le hfp,hgs.tsum_le_of_sum_range_le hgp⟩

end GramCov.LocalEnergy
