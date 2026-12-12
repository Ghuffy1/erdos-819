from pathlib import Path as P
import json,sys,os,subprocess as sp,hashlib,time,shlex,platform
os.chdir('/project')
audit=P('/audit')
out=audit/sys.argv[1]
out.mkdir()
def run(label,*cmd,check=True,seconds=720):
    cmd=list(map(str,cmd))
    print('begin',label,flush=True)
    start=time.monotonic()
    with (out/(label+'.log')).open('wb') as f:
        p=sp.run(cmd,stdout=f,stderr=sp.STDOUT,timeout=seconds)
    elapsed=round(time.monotonic()-start,2)
    data=(out/(label+'.log')).read_bytes()
    print(label,'exit',p.returncode,'duration',elapsed,flush=True)
    with (out/'commands.jsonl').open('a') as f:print(json.dumps(dict(label=label,cwd=os.getcwd(),argv=cmd,exit=p.returncode,elapsed_sec=elapsed,log_sha256=hashlib.sha256(data).hexdigest())),file=f)
    if p.returncode and check:print(data.decode(errors='replace')[-1500:]);sys.exit(p.returncode)
def deps(label):
    checks=[]
    for pkg in json.loads(P('lake-manifest.json').read_bytes())['packages']:
        d='.lake/packages/'+pkg['name']
        h=sp.check_output(['git','-C',d,'rev-parse','HEAD'],text=True).strip()
        dirty=sp.check_output(['git','-C',d,'status','--porcelain','-uno'],text=True).strip()
        assert not dirty and h==pkg['rev'],(pkg,h,dirty[:160])
        checks.append([pkg['name'],pkg['url'],h,dirty])
    (out/(label+'.json')).write_text(json.dumps(checks,indent=2))
print(platform.platform())
print('uid',os.getuid(),'base',os.getcwd(), 'path',os.environ.get('PATH'))
if sys.argv[2]=='full':
    run('version','lean','--version')
    run('git-hash','lean','--githash')
    run('lake-version','lake','--version')
    run('git-status-start','git','status','--porcelain')
    run('branch-check','git','merge-base','--is-ancestor',json.loads((audit/'targets.json').read_bytes())['project']['commit'],'refs/heads/main')
    run('digests','sha256sum','-c','SHA256SUMS')
    deps('dependencies-before')
    for m in ['preflight','prepare']:
        run(m,'python3','/audit/audit.py',m,'/audit/targets.json','--out',out/m)
    assert not P('.lake/build').exists()
    run('build','lake','build')
    run('env','lake','env','printenv','LEAN_PATH')
    run('check','lake','env','lean','-j1','-s','65536','Check.lean')
    run('inspect','lake','env','lean','-j1','-s','65536','Inspect.lean')
if sys.argv[2] in ['full','targets']:
    run('target-checks','python3','/audit/audit.py','run','/audit/targets.json','--out',out/'checks','--lake','/lean/bin/lake','--timeout','270',check=False)
    run('git-diff','git','diff','--exit-code','HEAD')
    run('git-status-end','git','status','--porcelain','-uall')
    deps('dependencies-after')
if sys.argv[2]=='replay':
    run('replay','lake','env','lean','-j1','-s','65536','--run','/audit/Replay.lean')
if sys.argv[2]=='extra':
    run('extra','lake','env','lean','-j1','-s','65536','/audit/Extra.lean')
