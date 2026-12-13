import FrontierResearch.InertModel.LeafTest
import FrontierResearch.WrapTable

namespace FrontierResearch.InertModel

/-- Q042 holds for every tight pair, even when the old sort set is infinite. -/
theorem argumentTest {S : Type u} {P : Spec S} (h : WrapSort.Quiet P)
    {I : Interval.Bounds (WrapTable.add P)} (k : Interval.Tight I) :
    WrapSort.Check I WrapTable.More.o :=
  WrapSort.necessary k (postponement (WrapTable.quiet h))

end FrontierResearch.InertModel
