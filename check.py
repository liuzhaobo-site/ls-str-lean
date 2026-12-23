"""Build every local module. This certifies Lean declarations only."""
from pathlib import Path
import json,re,subprocess,os,sys,hashlib
root=Path(__file__).resolve().parent
base=root/'papers/TAC_STR/formal'
out=root/'logs'
out.mkdir(exist_ok=True)
os.chdir(base)
def run(name,*cmd):
 print(name,flush=True)
 with (out/(name+'.log')).open('w') as f:
  subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,check=True)
def require(ok,msg):
 if not ok: raise RuntimeError(msg)
require('version 4.24.0,' in subprocess.check_output(['lean','--version'],text=True),'Wrong Lean version')
for d in (base,root/'common'):
 for f in d.rglob('*.lean'):
  if '.lake' not in f.parts:
   require(not re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',f.read_text()),str(f))
print('Checking pinned dependencies',flush=True)
for item in json.loads((root/'common/lake-manifest.json').read_text())['packages']:
 d=root/'common/.lake/packages'/item['name']
 require(subprocess.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()==item['rev'],str(d))
 subprocess.run(['git','-C',d,'diff','--quiet','HEAD','--'],check=True)
 print(item['name'],item['rev'],flush=True)
run('build','lake','build')
t=json.loads(Path('targets.json').read_text())
targets=set(t['new'])|set(t['original'])|set(t['reuse'])
def audit(name,file,expected):
 run(name,'lake','env','lean',file)
 text=(out/(name+'.log')).read_text()
 deps={n:xs.replace(',',' ').split() for n,xs in re.findall(r"^'([^'\n]+)' depends on axioms: \[([^\]]*)\]",text,re.M)}
 for n in re.findall(r"^'([^'\n]+)' does not depend on any axioms",text,re.M):deps[n]=[]
 require(expected==set(deps),str(expected.symmetric_difference(deps)))
 for n,x in deps.items():require(set(x)<={'propext','Classical.choice','Quot.sound'},n)
 (out/(name+'.json')).write_text(json.dumps(deps,indent=2))
 print(name,len(deps),'checked',flush=True)
require(len(targets)==482 and len(t['r15'])==9,'Target count')
mapping=json.loads((root/'reports/mapping.json').read_text())
require(set(t['r15']) <= {n for row in mapping['items'] for n in row['paper_targets']},'Missing paper targets')
require(set(mapping['proofs'])==set(t['new']),'Mapping drift')
run('types','lake','env','lean','Types.lean')
expected_types=json.loads(Path('type-sha256.json').read_text())
actual={}
for line in (out/'types.log').read_text().splitlines():
 if line.startswith('["'):
  n,_=json.loads(line)
  require(n not in actual,n)
  actual[n]=hashlib.sha256(line.encode()).hexdigest()
require(set(actual)==targets==set(expected_types),'Incomplete type coverage')
for n in targets:
 require(actual[n]==expected_types[n],'Changed type: '+n)
for n,info in mapping['proofs'].items():
 require(info['type_sha256']==actual[n] and info['sha256']==hashlib.sha256(Path(info['file']).read_bytes()).hexdigest(),'Mapping: '+n)
print('Full elaborated types checked',len(actual),flush=True)
run('main','lake','env','lean','MainCheck.lean')
audit('targets','Audit.lean',targets)
run('graph','lake','env','lean','Graph.lean')
g={}
for line in (out/'graph.log').read_text().splitlines():
 if line.startswith('EDGE\t'):
  _,mod,n,*ds=line.split('\t')
  g.setdefault(n,[]).extend(ds)
history=set(re.findall(r'^#print axioms (.+)$',Path('History.lean').read_text(),re.M))
require(len(history)==3779 and len(t['original'])==31,'Registry size')
require((targets|history)<=g.keys(),str((targets|history)-g.keys()))
graph={n:sorted(set(ds)&g.keys()) for n,ds in g.items()}
def closure(n):
 seen=set()
 todo=[n]
 while todo:
  i=todo.pop()
  if i in seen:continue
  seen.add(i)
  todo.extend(graph[i])
 return seen
for n in targets:require(not closure(n).intersection(t['historical_helpers']),n)
(out/'local.json').write_text(json.dumps(graph,ensure_ascii=False))
(out/'dependencies.json').write_text(json.dumps({n:sorted(closure(n)) for n in sorted(targets)},ensure_ascii=False))
print('Local graph',len(g),'nodes. No historical sharp helpers in targets.',flush=True)
focus=json.loads((root/'reports/focus.json').read_text())
require(set(focus)==set(t['r15'])|{'TAC.performance11','TAC.remark_two12'},'Focus coverage')
for n,x in focus.items():
 require(sorted(closure(n))==x,'Changed dependencies: '+n)
 print(n,len(x),'closure checked',flush=True)
for n,x in {
 'TAC.MartingaleBounds.fixedscore_uniform':['TAC.MartingaleBounds.small_vector','TAC.MartingaleBounds.high_scalar'],
 'TAC.Delayed.gramtail_uniform':['TAC.Delayed.law_order','TAC.Delayed.delayed_comparison'],
 'TAC.Fir12.appendixB_uniform':['TAC.Fir12.change_prior','TAC.Fir12.maxnormal_random_uniform'],
 'TAC.Fir12.physical_maxnormal':['TAC.Fir12.appendixB_uniform','TAC.Fir.physical_lemma_seven','TAC.Fir9.stopping'],
 'TAC.Fir12.sharpFixed':['TAC.Fir12.sharpLocal','TAC.Fir9.nonexit','TAC.Stopped.simultaneous','TAC.Fir.physical_lemma_seven']
}.items():
 require(set(x)<=closure(n),'Missing proof step: '+n)
old,new=Path('Contracts.lean').read_text().split('\n-- r15 paper contracts\n')
require(set(re.findall(r':= @(TAC[.\w]+)\s*$',new,re.M))==set(t['r15']),'Strengthened contracts')
require(old=='import TAC\n'+''.join(line for line in Path('History.lean').read_text().splitlines(True) if not line.startswith(('#print ','#check ','#audit_theorem '))),'Type contract drift')
prior=re.findall(r':=\s*@([\w.]+)',old)
require(len(prior)==len(history) and set(prior)==history,'Historical type coverage')
print('Historical contracts matched by name',len(prior),flush=True)
run('registry','lake','env','lean','Registry.lean')
run('contracts','lake','env','lean','Contracts.lean')
if '--verbose-history' in sys.argv:
 audit('history','History.lean',history)
main=closure('TAC.performance11')
for name in ['TAC.fir_entry','TAC.energy11','TAC.joint11','TAC.sum11','TAC.stopped11','TAC.Arx.physical_gram','TAC.physical_nonexit','TAC.leverage_final','TAC.two_scores11','TAC.Blocks.lower_on_energy','TAC.restart_perturb']:
 require(name in main, name+' missing from main proof')
require('TAC.performance_from_arx' not in main,'Conditional endpoint used')
print('r15 passed: 482 targets, nine additional contracts, 3779 historical statements.')
